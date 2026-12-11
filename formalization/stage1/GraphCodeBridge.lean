import Std

namespace QRAC.GraphCode
/-- Vertex colors from the tree-edge labels of an oriented rooted path. -/
def pathPrefix (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => pathPrefix x i ^^ x i

/-- XOR over the `length` path edges starting at vertex `a`. -/
def segment (x : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => false
  | len+1 => segment x a len ^^ x (a+len)

theorem segment_eq (x : Nat → Bool) (a len : Nat) :
    segment x a len = (pathPrefix x a ^^ pathPrefix x (a+len)) := by
  induction len with
  | zero => simp [segment]
  | succ len ih =>
    rw [segment, ih, Nat.add_succ, pathPrefix]
    cases pathPrefix x a <;> cases pathPrefix x (a+len) <;> cases x (a+len) <;> decide

theorem prefix_xor (x y : Nat → Bool) (i : Nat) :
    pathPrefix (fun t => x t ^^ y t) i = (pathPrefix x i ^^ pathPrefix y i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [pathPrefix, ih]
    cases pathPrefix x i <;> cases pathPrefix y i <;> cases x i <;> cases y i <;> decide

/-- A graph consisting of an oriented spanning path on `n+1` vertices and indexed chords. -/
structure Layout (n : Nat) (C : Type) where
  a : C → Fin (n+1)
  b : C → Fin (n+1)
  sorted : ∀ c, (a c).val ≤ (b c).val

abbrev Labels (n : Nat) (C : Type) := Sum (Fin n) C → Bool

def extend {n : Nat} {C : Type} (x : Labels n C) (i : Nat) : Bool :=
  if h : i < n then x (.inl ⟨i,h⟩) else false

def anchored {n : Nat} {C : Type} (x : Labels n C) (j : Fin (n+1)) : Bool :=
  pathPrefix (extend x) j.val

def readout {n : Nat} {C : Type} (G : Layout n C) (v : Fin (n+1) → Bool) :
    Labels n C :=
  fun edge =>
    match edge with
    | .inl i => v i.castSucc ^^ v i.succ
    | .inr c => v (G.a c) ^^ v (G.b c)

/-- One syndrome bit per chord: path XOR between endpoints XOR chord label. -/
def syndrome {n : Nat} {C : Type} (G : Layout n C) (x : Labels n C) (c : C) : Bool :=
  (anchored x (G.a c) ^^ anchored x (G.b c)) ^^ x (.inr c)

theorem syndrome_fundamental_cycle {n : Nat} {C : Type} (G : Layout n C) (x : Labels n C)
    (c : C) :
    syndrome G x c =
      (segment (extend x) (G.a c).val ((G.b c).val-(G.a c).val) ^^ x (.inr c)) := by
  unfold syndrome anchored
  rw [segment_eq, Nat.add_sub_of_le (G.sorted c)]

theorem anchored_zero {n : Nat} {C : Type} (x : Labels n C) :
    anchored x ⟨0, Nat.zero_lt_succ n⟩ = false := rfl

theorem path_recovered {n : Nat} {C : Type} (G : Layout n C) (x : Labels n C) (i : Fin n) :
    readout G (anchored x) (.inl i) = x (.inl i) := by
  simp only [readout, anchored, Fin.val_castSucc, Fin.val_succ, pathPrefix, extend, dite_eq_left i.isLt]
  cases pathPrefix (extend x) i.val <;> cases x (.inl i) <;> decide

private theorem recover_cross {n : Nat} {C : Type} (x : Labels n C)
    (v : Fin (n+1) → Bool) (hp : ∀ i : Fin n, x (.inl i) = (v i.castSucc ^^ v i.succ))
    (i : Nat) (hi : i < n+1) :
    pathPrefix (extend x) i = (v ⟨0,Nat.zero_lt_succ _⟩ ^^ v ⟨i,hi⟩) := by
  induction i with
  | zero =>
    cases v ⟨0,Nat.zero_lt_succ n⟩ <;> rfl
  | succ i ih =>
    have h : i < n := by omega
    rw [pathPrefix, ih (by omega), extend, dite_eq_left h, hp ⟨i,h⟩]
    change ((v ⟨0, _⟩ ^^ v ⟨i, _⟩) ^^ (v ⟨i,_⟩ ^^ v ⟨i+1,_⟩)) =
      (v ⟨0,_⟩ ^^ v ⟨i+1,_⟩)
    cases v ⟨0,Nat.zero_lt_succ n⟩ <;> cases v ⟨i, Nat.lt_succ_of_lt h⟩ <;>
      cases v ⟨i+1,hi⟩ <;> decide

theorem kernel_iff_readout {n : Nat} {C : Type} (G : Layout n C) (x : Labels n C) :
    (∀ c, syndrome G x c = false) ↔
    ∃ v : Fin (n+1) → Bool, v ⟨0, Nat.zero_lt_succ n⟩ = false ∧ readout G v = x := by
  constructor
  · intro hx
    refine ⟨anchored x, anchored_zero x, funext ?_⟩
    intro e
    cases e with
    | inl i => exact path_recovered G x i
    | inr c =>
      have h := hx c
      simp only [readout] 
      unfold syndrome at h
      have aux (a b d : Bool) (hh : ((a ^^ b) ^^ d) = false) : (a ^^ b) = d := by
        cases a <;> cases b <;> cases d <;> simp_all
      exact aux _ _ _ h
  · rintro ⟨v,hv, rfl⟩ c
    have h (j : Fin (n+1)) : anchored (readout G v) j = v j := by
      unfold anchored
      rw [recover_cross (readout G v) v (fun _ => rfl) _ j.isLt, hv]
      cases v j <;> rfl
    simp only [syndrome, h, readout]
    cases v (G.a c) <;> cases v (G.b c) <;> decide

def add {n : Nat} {C : Type} (x y : Labels n C) : Labels n C :=
  fun e => x e ^^ y e

theorem syndrome_add {n : Nat} {C : Type} (G : Layout n C) (x y : Labels n C) (c : C) :
    syndrome G (add x y) c = (syndrome G x c ^^ syndrome G y c) := by
  have h (j : Fin (n+1)) :
      anchored (add x y) j = (anchored x j ^^ anchored y j) := by
    have he : extend (add x y) = fun i => extend x i ^^ extend y i := by
      funext i
      unfold extend add
      split <;> simp_all
    simp only [anchored, he, prefix_xor]
  simp only [syndrome, h, add]
  cases anchored x (G.a c) <;> cases anchored y (G.a c) <;>
    cases anchored x (G.b c) <;> cases anchored y (G.b c) <;>
    cases x (.inr c) <;> cases y (.inr c) <;> decide

/-- Taking XOR with a same-syndrome correction gives an anchored two-probe word. -/
theorem correction_recovered {n : Nat} {C : Type} (G : Layout n C) (x e : Labels n C)
    (hs : ∀ c, syndrome G x c = syndrome G e c) :
    ∃ v : Fin (n+1) → Bool, v ⟨0,Nat.zero_lt_succ n⟩ = false ∧
      ∀ f, (readout G v f ^^ x f) = e f := by
  have hk : ∀ c, syndrome G (add x e) c = false := by
    intro c
    rw [syndrome_add, hs c]
    cases syndrome G e c <;> decide
  obtain ⟨v, h0, hv⟩ := (kernel_iff_readout G (add x e)).mp hk
  refine ⟨v,h0,fun f => ?_⟩
  rw [hv]
  unfold add
  cases x f <;> cases e f <;> decide

/-- The root-color constraint removes exactly the global XOR redundancy. -/
theorem anchored_recovery_unique {n : Nat} {C : Type} (G : Layout n C)
    (x : Labels n C) (v : Fin (n+1) → Bool)
    (hv : v ⟨0, Nat.zero_lt_succ n⟩ = false) (hx : readout G v = x) :
    v = anchored x := by
  funext j
  subst x
  unfold anchored
  rw [recover_cross (readout G v) v (fun _ => rfl) _ j.isLt, hv]
  cases v j <;> rfl

/-- An arbitrary syndrome has a representative supported only on chords. -/
theorem syndrome_surjective {n : Nat} {C : Type} (G : Layout n C) (s : C → Bool) :
    ∃ x : Labels n C, (∀ c, syndrome G x c = s c) ∧ (∀ i, x (.inl i) = false) := by
  let x : Labels n C := fun e => e.elim (fun _ => false) s
  have h (i : Nat) : pathPrefix (extend x) i = false := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pathPrefix, ih]
      unfold extend
      split <;> rfl
  refine ⟨x, ?_, fun _ => rfl⟩
  intro c
  unfold syndrome anchored
  rw [h, h]
  change (false ^^ false ^^ s c) = s c
  cases s c <;> decide

/-- Errors of any endpoint-XOR readout belong to the input's syndrome coset. -/
theorem readout_errors_same_syndrome {n : Nat} {C : Type} (G : Layout n C)
    (x : Labels n C) (v : Fin (n+1) → Bool) (c : C)
    (hv : v ⟨0, Nat.zero_lt_succ n⟩ = false) :
    syndrome G (add (readout G v) x) c = syndrome G x c := by
  have h := (kernel_iff_readout G (readout G v)).mpr ⟨v,hv,rfl⟩
  rw [syndrome_add, h c]
  cases syndrome G x c <;> rfl

/-- The syndrome-labelled set of admissible error words equals the graph-code error set. -/
theorem error_coset_iff_readout {n : Nat} {C : Type} (G : Layout n C) (x e : Labels n C) :
    (∀ c, syndrome G x c = syndrome G e c) ↔
      ∃ v : Fin (n+1) → Bool, v ⟨0,Nat.zero_lt_succ n⟩ = false ∧
        ∀ f, (readout G v f ^^ x f) = e f := by
  constructor
  · exact correction_recovered G x e
  · rintro ⟨v,h0,hv⟩ c
    have he : add (readout G v) x = e := funext hv
    rw [← he, readout_errors_same_syndrome G x v c h0]

/-- Equivalence of the distances available to the encoder and the weights of corrections. -/
theorem distance_iff_correction_weight {n : Nat} {C : Type} (G : Layout n C)
    (edges : List (Sum (Fin n) C)) (x : Labels n C) (d : Nat) :
    (∃ e : Labels n C, (∀ c, syndrome G x c = syndrome G e c) ∧
      edges.countP e = d) ↔
    (∃ v : Fin (n+1) → Bool, v ⟨0,Nat.zero_lt_succ n⟩ = false ∧
      edges.countP (add (readout G v) x) = d) := by
  constructor
  · rintro ⟨e,he,hd⟩
    obtain ⟨v,hv,eq⟩ := correction_recovered G x e he
    exact ⟨v,hv,(funext eq : add (readout G v) x = e) ▸ hd⟩
  · rintro ⟨v,hv,hd⟩
    exact ⟨add (readout G v) x, fun c => (readout_errors_same_syndrome G x v c hv).symm, hd⟩

/-- True exactly on the single edge `j` of the ambient number line. -/
def singlePathEdge (j : Nat) (i : Nat) : Bool := decide (i = j)

theorem segment_single (j a l : Nat) :
    segment (singlePathEdge j) a l = decide (a ≤ j ∧ j < a+l) := by
  induction l with
  | zero => simp [segment]
  | succ l ih =>
    rw [segment, ih]
    unfold singlePathEdge
    by_cases he : a+l=j
    · simp [he,
        show a ≤ j ∧ j < a+(l+1) by omega]
    · have hiff : (a ≤ j ∧ j < a+(l+1)) ↔ (a ≤ j ∧ j < a+l) := by omega
      simp [he, hiff]

/-- Single-edge errors are the generators of the finite syndrome computation. -/
def unit {n : Nat} {C : Type} [DecidableEq C] (e : Sum (Fin n) C) : Labels n C :=
  fun f => decide (f=e)

theorem syndrome_unit_path {n : Nat} {C : Type} [DecidableEq C] (G : Layout n C)
    (c : C) (j : Fin n) :
    syndrome G (unit (.inl j)) c =
       decide ((G.a c).val ≤ j.val ∧ j.val < (G.b c).val) := by
  rw [syndrome_fundamental_cycle]
  have he : extend (unit (C := C) (.inl j)) = singlePathEdge j.val := by
    funext i
    unfold extend unit singlePathEdge
    split
    · rename_i hi
      simp only [Sum.inl.injEq, Fin.ext_iff]
    · rename_i hi
      have hne : i ≠ j.val := by omega
      simp [hne]
  rw [he, segment_single, Nat.add_sub_of_le (G.sorted c)]
  simp [unit]

theorem syndrome_unit_chord {n : Nat} {C : Type} [DecidableEq C] (G : Layout n C)
    (c j : C) :
    syndrome G (unit (.inr j)) c = decide (c=j) := by
  apply Eq.trans (syndrome_fundamental_cycle G _ c)
  have h (a l : Nat) : segment (extend (unit (Sum.inr j : Sum (Fin n) C))) a l = false := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [segment, ih]
      unfold extend
      split <;> simp [unit]
  rw [h]
  simp [unit]

/-- The error word obtained by toggling a list of indexed edges. -/
def errorWord {n : Nat} {C : Type} [DecidableEq C] : List (Sum (Fin n) C) → Labels n C
  | [] => fun _ => false
  | e::es => add (unit e) (errorWord es)

/-- Reading a fixed syndrome coordinate, XOR of singleton checks equals the full check. -/
theorem syndrome_error_word {n : Nat} {C : Type} [DecidableEq C]
    (G : Layout n C) (es : List (Sum (Fin n) C)) (c : C) :
    syndrome G (errorWord es) c =
      (es.map (fun e => syndrome G (unit e) c)).foldr (· ^^ ·) false := by
  induction es with
  | nil =>
     have h (i : Nat) : pathPrefix (extend (errorWord ([] : List (Sum (Fin n) C)))) i = false := by
       induction i with
       | zero => rfl
       | succ i ih =>
         rw [pathPrefix, ih]
         unfold extend
         split <;> rfl
     simp only [syndrome, anchored, h]
     rfl
  | cons e es ih =>
     simp only [errorWord, syndrome_add, List.map_cons, List.foldr_cons, ih]

theorem errorWord_false_of_not_mem {n : Nat} {C : Type} [DecidableEq C]
    (j : Sum (Fin n) C) (es : List (Sum (Fin n) C)) (h : j ∉ es) :
    errorWord es j = false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hn : j ≠ e := fun he => h (List.mem_cons.mpr (Or.inl he))
    have ht : j ∉ es := fun hm => h (List.mem_cons.mpr (Or.inr hm))
    simp [errorWord, add, unit, hn, ih ht]

theorem errorWord_eq_mem_of_nodup {n : Nat} {C : Type} [DecidableEq C]
    (j : Sum (Fin n) C) (es : List (Sum (Fin n) C)) (h : es.Nodup) :
    errorWord es j = decide (j ∈ es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨he,ht⟩ := List.nodup_cons.mp h
    by_cases eq : j=e
    · subst j
      simp [errorWord, add, unit, errorWord_false_of_not_mem e es he]
    · simp [errorWord, add, unit, eq, List.mem_cons, ih ht]

theorem errorWord_support {n : Nat} {C : Type} [DecidableEq C]
    (edges : List (Sum (Fin n) C)) (e : Labels n C) (hnd : edges.Nodup)
    (hcomplete : ∀ x, x ∈ edges) :
    errorWord (edges.filter e) = e := by
  funext j
  have hf : (edges.filter e).Nodup := List.Sublist.nodup List.filter_sublist hnd
  rw [errorWord_eq_mem_of_nodup _ _ hf]
  simp [List.mem_filter, hcomplete]

private theorem countP_mono_aux {A : Type} (edges : List A) (p q : A → Bool)
    (h : ∀ j ∈ edges, p j = true → q j = true) :
    edges.countP p ≤ edges.countP q := by
  induction edges with
  | nil => simp
  | cons j js ih =>
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hh := h j (List.mem_cons_self)
    cases hp : p j <;> cases hq : q j <;>
      simp_all <;> omega

private theorem count_membership_cons_le {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (edges : List A) (hnd : edges.Nodup) (e : A) (es : List A) :
    edges.countP (fun j => decide (j ∈ e::es)) ≤
    1 + edges.countP (fun j => decide (j ∈ es)) := by
  induction edges with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hnd
    by_cases hj : j=e
    · subst j
      have hh : js.countP (fun j => decide (j ∈ e::es)) =
          js.countP (fun j => decide (j ∈ es)) := by
        apply List.countP_congr
        intro j hj
        have hne : j ≠ e := fun h => hn (h ▸ hj)
        simp [List.mem_cons,hne]
      rw [List.countP_cons, List.countP_cons, hh]
      simp
      split <;> omega
    · have hi := ih ht
      by_cases hm : j ∈ es
      · rw [List.countP_cons, List.countP_cons]
        have hx : (decide (j ∈ e::es) : Bool) = true := by simp [List.mem_cons,hm]
        have hy : (decide (j ∈ es) : Bool) = true := by simp [hm]
        rw [hx,hy]
        omega
      · rw [List.countP_cons, List.countP_cons]
        have hx : (decide (j ∈ e::es) : Bool) = false := by simp [List.mem_cons,hm,hj]
        have hy : (decide (j ∈ es) : Bool) = false := by simp [hm]
        rw [hx,hy]
        exact hi

theorem error_weight_le_number_of_toggles {n : Nat} {C : Type} [DecidableEq C]
    (edges : List (Sum (Fin n) C)) (hnd : edges.Nodup) (es : List (Sum (Fin n) C)) :
    edges.countP (errorWord es) ≤ es.length := by
  have hm : edges.countP (errorWord es) ≤ edges.countP (fun j => decide (j ∈ es)) := by
    apply countP_mono_aux
    intro j _ he
    by_cases hj : j ∈ es
    · simp [hj]
    · rw [errorWord_false_of_not_mem _ _ hj] at he
      contradiction
  apply Nat.le_trans hm
  clear hm
  induction es with
  | nil => simp
  | cons e es ih =>
    have h := count_membership_cons_le edges hnd e es
    apply Nat.le_trans h
    simpa only [List.length_cons,Nat.add_comm 1] using Nat.succ_le_succ ih

/-- Shortest toggle-list length matches minimal correction weight for any graph
    with a complete, repetition-free edge list. -/
theorem short_toggles_iff_short_correction {n : Nat} {C : Type} [DecidableEq C]
    (G : Layout n C) (edges : List (Sum (Fin n) C)) (hnd : edges.Nodup)
    (hcomplete : ∀ x, x ∈ edges) (s : C → Bool) (r : Nat) :
    (∃ es : List (Sum (Fin n) C), es.length ≤ r ∧
      ∀ c, syndrome G (errorWord es) c = s c) ↔
    (∃ e : Labels n C, edges.countP e ≤ r ∧ ∀ c, syndrome G e c = s c) := by
  constructor
  · rintro ⟨es,hl,hs⟩
    exact ⟨errorWord es, Nat.le_trans (error_weight_le_number_of_toggles edges hnd es) hl, hs⟩
  · rintro ⟨e,hw,hs⟩
    rw [List.countP_eq_length_filter] at hw
    refine ⟨edges.filter e, hw, ?_⟩
    rw [errorWord_support edges e hnd hcomplete]
    exact hs

namespace Witness
/-- Closing edge of the 24-cycle, followed by the matching edges in ascending left endpoint. -/
def chords : Fin 13 → Nat × Nat :=
  fun i =>
    #[(0,23), (0,12), (1,8), (2,19), (3,15), (4,11), (5,22),
      (6,18), (7,14), (9,21), (10,17), (13,20), (16,23)][i.val]'(by exact i.isLt)

theorem bounds : ∀ i, (chords i).1 < 24 ∧ (chords i).2 < 24 ∧ (chords i).1 ≤ (chords i).2 := by decide

/-- Check the graph description via LCF (12, 7, -7) repeated eight times. -/
def lcfStep (i : Nat) : Nat := #[12,7,17][i % 3]'(by
  simpa using Nat.mod_lt i (by decide : 0 < 3))
def lcfTarget (i : Nat) : Nat := (i + lcfStep i) % 24
theorem lcf_is_perfect_matching : ∀ i : Fin 24,
    lcfTarget (lcfTarget i.val) = i.val ∧ lcfTarget i.val ≠ i.val := by decide

def lcfChords : List (Nat × Nat) :=
    (0,23) :: (((List.range 24).map (fun i => (i,lcfTarget i))).filter fun p => p.1 < p.2)
theorem lcf_matches_chords : lcfChords = List.ofFn chords := by decide

def layout : Layout 23 (Fin 13) where
  a i := ⟨(chords i).1, (bounds i).1⟩
  b i := ⟨(chords i).2, (bounds i).2.1⟩
  sorted i := (bounds i).2.2

/-- All 36 syndrome columns, ordered along the path and then by `chords`. -/
def columns : Array Nat :=
  #[3, 7, 15, 31, 63, 127, 255, 511, 507, 1019, 2043, 2011,
    2009, 4057, 3801, 3785, 7881, 6857, 6729, 6721, 4673, 4161, 4097,
    1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]

def pathColumn (i : Fin 23) : Nat := columns[i.val]'(by change i.val < 36; omega)
def chordColumn (i : Fin 13) : Nat := columns[23+i.val]'(by change 23+i.val < 36; omega)

theorem path_column_interval : ∀ (c : Fin 13) (j : Fin 23),
    (pathColumn j).testBit c.val = decide ((chords c).1 ≤ j.val ∧ j.val < (chords c).2) := by
  decide

theorem chord_column_singleton : ∀ (c j : Fin 13),
    (chordColumn j).testBit c.val = decide (c=j) := by
  decide

/-- Every bit of each path column is the syndrome of the corresponding singleton error. -/
theorem path_column_is_syndrome (c : Fin 13) (j : Fin 23) :
    (pathColumn j).testBit c.val = syndrome layout (unit (.inl j)) c := by
  rw [syndrome_unit_path, path_column_interval]
  rfl

/-- Every bit of each chord column is the syndrome of the corresponding singleton error. -/
theorem chord_column_is_syndrome (c j : Fin 13) :
    (chordColumn j).testBit c.val = syndrome layout (unit (.inr j)) c := by
  rw [syndrome_unit_chord, chord_column_singleton]

abbrev Edge := Sum (Fin 23) (Fin 13)

def column : Edge → Nat := Sum.elim pathColumn chordColumn

/-- Bit-packed syndrome of a list of edge toggles. -/
def maskedError (es : List Edge) : Nat := (es.map column).foldr (· ^^^ ·) 0

/-- Bitwise XOR of concrete columns equals the abstract syndrome of the toggled edges. -/
theorem masked_error_correct (es : List Edge) (c : Fin 13) :
    (maskedError es).testBit c.val = syndrome layout (errorWord es) c := by
  induction es with
  | nil => rw [syndrome_error_word]; simp [maskedError]
  | cons e es ih =>
    change (column e ^^^ maskedError es).testBit c.val = syndrome layout (add (unit e) (errorWord es)) c
    rw [Nat.testBit_xor, syndrome_add, ih]
    cases e with
    | inl j =>
      exact congrArg (fun b => b ^^ syndrome layout (errorWord es) c) (path_column_is_syndrome c j)
    | inr j =>
      exact congrArg (fun b => b ^^ syndrome layout (errorWord es) c) (chord_column_is_syndrome c j)

theorem bounded_columns : ∀ i : Fin 36, columns[i.val]'(by exact i.isLt) < 8192 := by decide

def edges : List Edge := List.ofFn (fun i : Fin 23 => Sum.inl i) ++
    List.ofFn (fun j : Fin 13 => Sum.inr j)
theorem edges_nodup : edges.Nodup := by decide
theorem edges_complete (j : Edge) : j ∈ edges := by
  unfold edges
  cases j with
  | inl i => exact List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))
  | inr j => exact List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨j,rfl⟩))

theorem radius_iff_encoded_distance (x : Labels 23 (Fin 13)) (r : Nat) :
    (∃ es : List Edge, es.length ≤ r ∧
      ∀ c : Fin 13, (maskedError es).testBit c.val = syndrome layout x c) ↔
    (∃ v : Fin 24 → Bool, v 0 = false ∧
      edges.countP (add (readout layout v) x) ≤ r) := by
  have ht := short_toggles_iff_short_correction layout edges edges_nodup edges_complete
    (syndrome layout x) r
  simp only [masked_error_correct]
  rw [ht]
  constructor
  · rintro ⟨e, hw, hsy⟩
    obtain ⟨v, hv, hd⟩ := (distance_iff_correction_weight layout edges x
      (edges.countP e)).mp ⟨e, fun c => (hsy c).symm, rfl⟩
    exact ⟨v, hv, hd ▸ hw⟩
  · rintro ⟨v,hv,hw⟩
    exact ⟨_, hw, fun c => readout_errors_same_syndrome layout x v c hv⟩

end Witness

#print axioms syndrome_fundamental_cycle
#print axioms path_recovered
#print axioms kernel_iff_readout
#print axioms syndrome_add
#print axioms correction_recovered
#print axioms anchored_recovery_unique
#print axioms syndrome_surjective
#print axioms error_coset_iff_readout
#print axioms distance_iff_correction_weight
#print axioms Witness.lcf_is_perfect_matching
#print axioms Witness.lcf_matches_chords
#print axioms Witness.path_column_is_syndrome
#print axioms Witness.chord_column_is_syndrome
#print axioms syndrome_error_word
#print axioms Witness.masked_error_correct
#print axioms errorWord_support
#print axioms error_weight_le_number_of_toggles
#print axioms short_toggles_iff_short_correction
#print axioms Witness.radius_iff_encoded_distance
#print axioms Witness.bounded_columns
end QRAC.GraphCode
