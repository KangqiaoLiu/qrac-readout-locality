import HammingFromRank
import Mathlib.InformationTheory.Hamming

namespace QRAC.GraphCode.Witness

/-- Only the 23 unfixed vertex bits are communicated. -/
abbrev Message := Fin 23 → Bool

/-- Vertex 0 is always false; vertex i+1 is stored at address i. -/
def anchor (m : Message) : Fin 24 → Bool := Fin.cases false m
def truncate (v : Fin 24 → Bool) : Message := fun i => v i.succ

@[simp] theorem anchor_zero (m : Message) : anchor m 0 = false := rfl
@[simp] theorem anchor_succ (m : Message) (i : Fin 23) : anchor m i.succ = m i := by simp [anchor]

theorem anchor_truncate (v : Fin 24 → Bool) (h : v 0 = false) : anchor (truncate v) = v := by
  funext i
  induction i using Fin.cases with
  | zero => exact h.symm
  | succ i => simp [truncate]

def encodeWord (m : Message) : Edge → Bool := readout layout (anchor m)

private def edgeUniverse : Finset Edge := ⟨edges, edges_nodup⟩
private theorem edgeUniverse_eq : edgeUniverse = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true]
  show i ∈ (edges : Multiset Edge)
  exact edges_complete i

theorem listWeight_eq_hammingDist (y x : Edge → Bool) :
    edges.countP (add y x) = hammingDist y x := by
  unfold hammingDist
  rw [← edgeUniverse_eq]
  have hf : edges.filter (add y x) = edges.filter (fun e => decide (y e ≠ x e)) := by
    congr 1
  rw [List.countP_eq_length_filter, hf]
  rfl

abbrev goalRank (rank : Nat → Nat) (x : Edge → Bool) : Nat :=
  rank (packSyndromeBits (syndrome layout x))

def AllRanksCertified (rank : Nat → Nat) : Prop :=
  ∀ s : Nat, s < 8192 →
    (∃ l : List Nat, (∀ g ∈ l, g ∈ colList) ∧ walk s l = 0 ∧ l.length = rank s) ∧
    (∀ l : List Nat, (∀ g ∈ l, g ∈ colList) → walk s l = 0 → rank s ≤ l.length)

theorem certified_nearest_message (rank : Nat → Nat) (h : AllRanksCertified rank) (x : Edge → Bool) :
    (∃ m : Message, hammingDist (encodeWord m) x = goalRank rank x) ∧
    (∀ m : Message, goalRank rank x ≤ hammingDist (encodeWord m) x) := by
  obtain ⟨⟨v,hv,he⟩, hmin⟩ := every_input_nearest_word_of_certified_ranks rank h x
  constructor
  · refine ⟨truncate v, ?_⟩
    simpa [← listWeight_eq_hammingDist, encodeWord, anchor_truncate v hv] using he
  · intro m
    rw [← listWeight_eq_hammingDist]
    exact hmin (anchor m) (anchor_zero m)

noncomputable def makeEncoder {rank : Nat → Nat}
    (chooseNearest : ∀ x : Edge → Bool, ∃ m : Message, hammingDist (encodeWord m) x = goalRank rank x)
    (x : Edge → Bool) : Message := Classical.choose (chooseNearest x)

theorem makeEncoder_exact {rank : Nat → Nat}
    (chooseNearest : ∀ x : Edge → Bool, ∃ m : Message, hammingDist (encodeWord m) x = goalRank rank x)
    (x : Edge → Bool) :
    hammingDist (encodeWord (makeEncoder chooseNearest x)) x = goalRank rank x :=
  Classical.choose_spec (chooseNearest x)

/-- Vertex 0 returns a known constant and never reads a message cell. -/
def vertexAddress (v : Fin 24) : Option (Fin 23) := Fin.cases none some v

def probe (m : Message) (addr : Option (Fin 23)) : Bool := addr.elim false m

theorem probe_vertex (m : Message) (v : Fin 24) : probe m (vertexAddress v) = anchor m v := by
  induction v using Fin.cases with
  | zero => rfl
  | succ v => simp [probe, vertexAddress]

def queryAddresses (e : Edge) : Option (Fin 23) × Option (Fin 23) :=
  match e with
  | .inl i => (vertexAddress i.castSucc, vertexAddress i.succ)
  | .inr j => (vertexAddress (layout.a j), vertexAddress (layout.b j))

theorem encodeWord_two_probes (m : Message) (e : Edge) :
    encodeWord m e = (probe m (queryAddresses e).1 ^^ probe m (queryAddresses e).2) := by
  cases e <;> simp only [encodeWord, queryAddresses, readout, probe_vertex]

def fixedSeedRead (p : Edge ≃ Edge) (mask : Edge → Bool) (m : Message) (i : Edge) : Bool :=
    encodeWord m (p i) ^^ mask i

theorem fixedSeedRead_two_probes (p : Edge ≃ Edge) (mask : Edge → Bool) (m : Message) (i : Edge) :
    fixedSeedRead p mask m i =
      ((probe m (queryAddresses (p i)).1 ^^ probe m (queryAddresses (p i)).2) ^^ mask i) := by
  rw [fixedSeedRead, encodeWord_two_probes]

theorem fixedSeedRead_depends_only_on_probes (p : Edge ≃ Edge) (mask : Edge → Bool)
    (m m' : Message) (i : Edge)
    (h₁ : probe m (queryAddresses (p i)).1 = probe m' (queryAddresses (p i)).1)
    (h₂ : probe m (queryAddresses (p i)).2 = probe m' (queryAddresses (p i)).2) :
    fixedSeedRead p mask m i = fixedSeedRead p mask m' i := by
  rw [fixedSeedRead_two_probes, fixedSeedRead_two_probes, h₁, h₂]

#print axioms certified_nearest_message
#print axioms makeEncoder_exact
#print axioms fixedSeedRead_two_probes
#print axioms fixedSeedRead_depends_only_on_probes

end QRAC.GraphCode.Witness
