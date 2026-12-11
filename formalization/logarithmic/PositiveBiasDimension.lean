import PrivateRAC
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

open scoped BigOperators
namespace QRAC.Logarithmic

private def affineScoreLinear {n M : ℕ} (P : PrivateRAC n M) :
    (ℝ × (Fin n → ℝ)) →ₗ[ℝ] (Fin M → ℝ) where
  toFun z u := z.1 + ∑ i, z.2 i * P.answer u i
  map_add' a b := by
    funext u
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' k a := by
    funext u
    change k*a.1 + ∑ i, (k*a.2 i)*P.answer u i = k*(a.1 + ∑ i, a.2 i*P.answer u i)
    simp only [mul_add, Finset.mul_sum, mul_assoc]

theorem positive_bias_dimension {n M : ℕ} (P : PrivateRAC n M) {s : ℝ}
    (hs : 0 < s) (h : Guarantees P s) : n+1 ≤ M := by
  let L := affineScoreLinear P
  have hI : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    rintro ⟨d,a⟩ hzero
    have hz (u : Fin M) : d + ∑ i, a i * P.answer u i = 0 := by
      exact congrFun (LinearMap.mem_ker.mp hzero) u
    obtain ⟨u, hu⟩ := support_of_guarantees P h a
    obtain ⟨v, hv⟩ := support_of_guarantees P h (-a)
    simp only [Pi.neg_apply, abs_neg, neg_mul, Finset.sum_neg_distrib] at hv
    have hsum : (∑ i, |a i|) ≤ 0 := by
      by_contra! hpos
      have hsp := mul_pos hs hpos
      linarith [hz u, hz v]
    have ha : a = 0 := by
      funext i
      have hi : |a i| ≤ ∑ j, |a j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
      exact abs_eq_zero.mp (le_antisymm (hi.trans hsum) (abs_nonneg _))
    have hd : d = 0 := by simpa [ha] using hz u
    simp [ha, hd]
  have hd := LinearMap.finrank_le_finrank_of_injective hI
  simpa [L, Module.finrank_prod, Module.finrank_pi, Nat.add_comm] using hd

#print axioms positive_bias_dimension
end QRAC.Logarithmic
