import GraphCodeBridge
namespace QRAC.GraphCode.Witness

def colList := edges.map column
theorem colList_eq : colList = columns.toList := by decide

def walk (s : Nat) (moves : List Nat) : Nat := moves.foldl (· ^^^ ·) s

theorem walk_eq (s : Nat) (moves : List Nat) :
    walk s moves = s ^^^ moves.foldr (· ^^^ ·) 0 := by
  induction moves generalizing s with
  | nil => simp [walk]
  | cons g gs ih =>
    change walk (s ^^^ g) gs = s ^^^ (g ^^^ gs.foldr (· ^^^ ·) 0)
    rw [ih, Nat.xor_assoc]

private theorem represent_moves (l : List Nat) (hm : ∀ g ∈ l, g ∈ colList) :
    ∃ es : List Edge, es.map column = l ∧ es.length = l.length := by
  induction l with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons g gs ih =>
    obtain ⟨e,_,he⟩ := List.mem_map.mp <| hm g List.mem_cons_self
    obtain ⟨es,hl,hlen⟩ := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    exact ⟨e::es, by simp[he,hl], by simp[hlen]⟩

private theorem column_lt (e : Edge) : column e < 8192 := by
  cases e with
  | inl j => exact bounded_columns ⟨j.val, by omega⟩
  | inr j => exact bounded_columns ⟨23+j.val, by omega⟩

private theorem masked_high_zero (es : List Edge) {i : Nat} (hi : 13 ≤ i) :
    (maskedError es).testBit i = false := by
  induction es with
  | nil => simp [maskedError]
  | cons e es ih =>
    change (column e ^^^ maskedError es).testBit i = false
    have hn : column e < 2 ^ i := Nat.lt_of_lt_of_le (column_lt e)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
    rw [Nat.testBit_xor, Nat.testBit_lt_two_pow hn, ih]
    rfl

theorem xor_needs_equal (a b : Nat) : (a ^^^ b) = 0 ↔ a = b := by
  constructor
  · intro h
    have hh := congrArg (fun k => a ^^^ k) h
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at hh
    exact hh.symm
  · rintro rfl
    exact Nat.xor_self _

/-- Shortest column-walk length equals nearest Hamming distance at the given syndrome. -/
theorem nearest_word_of_rank (x : Labels 23 (Fin 13)) (s rank : Nat) (hs : s < 8192)
    (pack : ∀ c : Fin 13, s.testBit c.val = syndrome layout x c)
    (attain : ∃ l : List Nat, (∀ g ∈ l, g ∈ colList) ∧ walk s l = 0 ∧ l.length = rank)
    (minimal : ∀ l : List Nat, (∀ g ∈ l, g ∈ colList) → walk s l = 0 → rank ≤ l.length) :
    (∃ v : Fin 24 → Bool, v 0 = false ∧ edges.countP (add (readout layout v) x) = rank) ∧
    (∀ v : Fin 24 → Bool, v 0 = false → rank ≤ edges.countP (add (readout layout v) x)) := by
  have hmin (v : Fin 24 → Bool) (hv : v 0 = false) :
      rank ≤ edges.countP (add (readout layout v) x) := by
    let r := edges.countP (add (readout layout v) x)
    obtain ⟨es,hl,hbits⟩ := (radius_iff_encoded_distance x r).mpr ⟨v,hv,Nat.le_refl _⟩
    have hmask : maskedError es = s := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 13
      · exact (hbits ⟨i,hi⟩).trans (pack ⟨i,hi⟩).symm
      · have hpow : s < 2^i := Nat.lt_of_lt_of_le hs
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 ≤ i))
        exact (masked_high_zero es (by omega)).trans (Nat.testBit_lt_two_pow hpow).symm
    have hw : walk s (es.map column) = 0 := by
      rw [walk_eq]
      change s ^^^ maskedError es = 0
      exact (xor_needs_equal _ _).mpr hmask.symm
    have hvalid : ∀ g ∈ es.map column, g ∈ colList := by
      intro g hg
      obtain ⟨e,_,he⟩ := List.mem_map.mp hg
      exact List.mem_map.mpr ⟨e,edges_complete e,he⟩
    exact Nat.le_trans (by simpa using minimal _ hvalid hw) hl
  obtain ⟨l,hl,hz,hr⟩ := attain
  obtain ⟨es,he,hsize⟩ := represent_moves l hl
  have hw : s ^^^ maskedError es = 0 := by
    rw [walk_eq] at hz
    unfold maskedError
    rw [he]
    exact hz
  have hm : s = maskedError es := (xor_needs_equal _ _).mp hw
  have hb (c : Fin 13) : (maskedError es).testBit c.val = syndrome layout x c :=
    hm ▸ pack c
  obtain ⟨v,hv,hge⟩ := (radius_iff_encoded_distance x rank).mp ⟨es,by omega,hb⟩
  exact ⟨⟨v,hv,Nat.le_antisymm hge (hmin v hv)⟩,hmin⟩

def packSyndromeBits (x : Fin 13 → Bool) : Nat := (BitVec.ofBoolListLE (List.ofFn x)).toNat

theorem packSyndromeBits_lt (x : Fin 13 → Bool) : packSyndromeBits x < 8192 := by
  unfold packSyndromeBits
  apply BitVec.toNat_lt_twoPow_of_le (n := 13)
  simp

theorem packSyndromeBits_spec (x : Fin 13 → Bool) (i : Fin 13) :
    (packSyndromeBits x).testBit i.val = x i := by
  unfold packSyndromeBits
  rw [BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  have h : i.val < (List.ofFn x).length := by simp
  rw [← List.getElem_eq_getD (h := h), List.getElem_ofFn]

theorem every_input_nearest_word_of_certified_ranks
    (rank : Nat → Nat)
    (h : ∀ s : Nat, s < 8192 →
      (∃ l : List Nat, (∀ g ∈ l, g ∈ colList) ∧ walk s l = 0 ∧ l.length = rank s) ∧
      (∀ l : List Nat, (∀ g ∈ l, g ∈ colList) → walk s l = 0 → rank s ≤ l.length))
    (x : Labels 23 (Fin 13)) :
    let k := rank (packSyndromeBits (syndrome layout x))
    (∃ v : Fin 24 → Bool, v 0 = false ∧ edges.countP (add (readout layout v) x) = k) ∧
    (∀ v : Fin 24 → Bool, v 0 = false → k ≤ edges.countP (add (readout layout v) x)) := by
  let z := packSyndromeBits (syndrome layout x)
  have hz := packSyndromeBits_lt (syndrome layout x)
  exact nearest_word_of_rank x z (rank z) hz (packSyndromeBits_spec _)
    (h z hz).1 (h z hz).2

#print axioms nearest_word_of_rank
#print axioms every_input_nearest_word_of_certified_ranks
end QRAC.GraphCode.Witness
