import HammingFromRank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

open scoped BigOperators
namespace QRAC.GraphCode.Witness

private theorem anchored_eq_of_path {x y : Edge → Bool}
    (h : ∀ i : Fin 23, x (.inl i) = y (.inl i)) (j : Fin 24) :
    anchored x j = anchored y j := by
  unfold anchored
  have he : extend x = extend y := by
    funext u
    unfold extend
    split_ifs with hu
    · exact h ⟨u, hu⟩
    · rfl
  rw [he]

noncomputable def wordEquivSyndrome :
    (Edge → Bool) ≃ ((Fin 23 → Bool) × (Fin 13 → Bool)) :=
  Equiv.ofBijective (fun x => (fun i => x (.inl i), syndrome layout x)) (by
    classical
    apply (Fintype.bijective_iff_injective_and_card _).2
    constructor
    · intro x y hxy
      have hp : ∀ i : Fin 23, x (.inl i) = y (.inl i) :=
        fun i => congrFun (congrArg Prod.fst hxy) i
      have hs : ∀ c : Fin 13, syndrome layout x c = syndrome layout y c :=
        fun c => congrFun (congrArg Prod.snd hxy) c
      funext e
      cases e with
      | inl i => exact hp i
      | inr c =>
        have hh := hs c
        unfold syndrome at hh
        rw [anchored_eq_of_path hp (layout.a c), anchored_eq_of_path hp (layout.b c)] at hh
        exact Bool.xor_right_inj.mp hh
    · simp)

noncomputable def packedEquiv : (Fin 13 → Bool) ≃ Fin 8192 :=
  Equiv.ofBijective (fun s => ⟨packSyndromeBits s, packSyndromeBits_lt s⟩) (by
    classical
    apply (Fintype.bijective_iff_injective_and_card _).2
    constructor
    · intro s t h
      have hp := congrArg Fin.val h
      funext i
      rw [← packSyndromeBits_spec s i, ← packSyndromeBits_spec t i]
      exact congrArg (fun v : Nat => v.testBit i.val) hp
    · simp)

private theorem listRangeSum (f : Nat → Nat) (n : Nat) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, List.range_succ, ih]

theorem syndrome_rank_total_fin (f : Nat → Nat) :
    (∑ x : Edge → Bool, f (packSyndromeBits (syndrome layout x))) =
      2^23 * (∑ s : Fin 8192, f s.val) := by
  classical
  calc
    _ = ∑ p : (Fin 23 → Bool) × (Fin 13 → Bool), f (packSyndromeBits p.2) :=
      Equiv.sum_comp wordEquivSyndrome (fun p => f (packSyndromeBits p.2))
    _ = ∑ _p : (Fin 23 → Bool), ∑ s : (Fin 13 → Bool), f (packSyndromeBits s) :=
      Fintype.sum_prod_type _
    _ = 2^23 * (∑ s : Fin 8192, f s.val) := by
      change (∑ _p : (Fin 23 → Bool), ∑ s : (Fin 13 → Bool), f (packedEquiv s).val) = _
      rw [Equiv.sum_comp packedEquiv (fun s => f s.val)]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      simp
theorem syndrome_rank_total (f : Nat → Nat) :
    (∑ x : Edge → Bool, f (packSyndromeBits (syndrome layout x))) =
      2^23 * ((List.range 8192).map f).sum := by
  calc
    _ = 2^23 * (∑ s : Fin 8192, f s.val) := syndrome_rank_total_fin f
    _ = 2^23 * (∑ i ∈ Finset.range 8192, f i) := by
      rw [Finset.sum_fin_eq_sum_range]
      apply congrArg (fun d : Nat => 2^23 * d)
      apply Finset.sum_congr rfl
      intro i hi
      rw [dite_eq_left (Finset.mem_range.mp hi)]
    _ = _ := by rw [listRangeSum]

#print axioms syndrome_rank_total
end QRAC.GraphCode.Witness
