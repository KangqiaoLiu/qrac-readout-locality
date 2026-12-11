import Mathlib.Analysis.Convex.Combination
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Pi

open scoped BigOperators
namespace QRAC.Logarithmic

theorem mem_convexHull_range_iff_exists_distribution
    {J I : Type*} [Fintype J] (v : J → I → ℝ) (y : I → ℝ) :
    y ∈ convexHull ℝ (Set.range v) ↔
      ∃ p : J → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
        ∀ i, y i = ∑ j, p j * v j i := by
  classical
  constructor
  · intro h
    rw [convexHull_range_eq_exists_affineCombination] at h
    obtain ⟨s, w, hw₀, hw₁, hwy⟩ := h
    let p : J → ℝ := fun j => if j ∈ s then w j else 0
    have hp : ∀ j, 0 ≤ p j := by
      intro j
      by_cases hj : j ∈ s
      · simpa [p, hj] using hw₀ j hj
      · simp [p, hj]
    have hzero (j : J) (hj : j ∉ s) : p j = 0 := by simp [p, hj]
    have heq (j : J) (hj : j ∈ s) : p j = w j := by simp [p, hj]
    refine ⟨p, hp, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hzero j hj)]
      exact (Finset.sum_congr rfl heq).trans hw₁
    · intro i
      have hz : ∀ j ∈ (Finset.univ : Finset J), j ∉ s → p j * v j i = 0 := by
        intro j _ hj
        rw [hzero j hj, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ s) hz]
      rw [Finset.affineCombination_eq_linear_combination s v w hw₁] at hwy
      calc
        y i = ∑ j ∈ s, w j * v j i := by
          rw [← hwy]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        _ = _ := by apply Finset.sum_congr rfl; intro j hj; rw [heq j hj]
  · rintro ⟨p, hp, hsum, hy⟩
    exact mem_convexHull_of_exists_fintype p v hp hsum
      (fun j => Set.mem_range_self j) (by
        funext i
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hy i).symm)

#print axioms mem_convexHull_range_iff_exists_distribution
end QRAC.Logarithmic
