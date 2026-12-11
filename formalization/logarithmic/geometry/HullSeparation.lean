import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic
open scoped BigOperators
namespace QRAC.Logarithmic

noncomputable section
def rowFunctional {I : Type*} [Fintype I] (a : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, a i * x i
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

/-- A point is in a finite row hull exactly when every linear direction is supported. -/
theorem hull_iff_direction {J I : Type*} [Fintype J] [Fintype I]
    (v : J → I → ℝ) (y : I → ℝ) :
    y ∈ convexHull ℝ (Set.range v) ↔
    ∀ a : I → ℝ, ∃ j, (∑ i, a i*y i) ≤ ∑ i, a i*v j i := by
  classical
  constructor
  · intro hy a
    by_contra! h
    let L := rowFunctional a
    have hsub : Set.range v ⊆ {z | L z < L y} := by
      rintro _ ⟨i,rfl⟩
      exact h i
    exact (lt_irrefl (L y)) ((convexHull_min hsub (convex_halfSpace_lt L.isLinear (L y))) hy)
  · intro hh
    by_contra hy
    have hc := (Set.finite_range v).isCompact_convexHull ℝ
    obtain ⟨f,t,hlo,hhi⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Set.range v)) hc.isClosed hy
    let a (i : I) := f (Pi.single i (1:ℝ))
    have repr (z : I → ℝ) : f z = ∑ i, a i*z i := by
      have hz : z = ∑ i, z i • (Pi.single i (1:ℝ) : I→ℝ) := by
        funext k; simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply]
      calc
        f z = f (∑ i, z i • (Pi.single i (1:ℝ) : I→ℝ)) := congrArg f hz
        _ = _ := by simp [map_sum,map_smul,a,mul_comm]
    obtain ⟨j,hj⟩ := hh a
    rw [← repr y,← repr (v j)] at hj
    exact (not_le_of_gt (lt_trans (hlo (v j) (subset_convexHull ℝ _ (Set.mem_range_self j))) hhi)) hj
#print axioms hull_iff_direction
end
end QRAC.Logarithmic
namespace QRAC.Logarithmic
open scoped BigOperators
theorem mem_convexHull_of_support_dominance {n M : ℕ} (v : Fin M → Fin n → ℝ)
    (y : Fin n → ℝ) (h : ∀ w : Fin n → ℝ, ∃ j : Fin M, (∑ i,w i*y i) ≤ ∑ i,w i*v j i) :
    y ∈ convexHull ℝ (Set.range v) := (hull_iff_direction v y).2 h
end QRAC.Logarithmic
