import FiniteGrid
import OperationalGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Extend tests on a grid to the original private encoder/decoder model. -/
noncomputable section
open scoped BigOperators
namespace QRAC.LogGrid

theorem radial_extend {n K M : ℕ} (hn : 0<n) (hK : n<K)
    (D : Fin M → Vec n) (hD : ∀ u i, |D u i| ≤ 1) (b : ℝ)
    (hit : ∀ z : Grid n K, ∃ u, b ≤ project (direction hn z) (D u)) :
    QRAC.Logarithmic.supportsBias D (b-2*(n:ℝ)/K) := by
  intro x
  by_cases hx : l1 x=0
  · have hv : ∀ i, x i=0 := by
      intro i
      have h := coordinate_le x i
      rw [hx] at h
      exact abs_nonpos_iff.mp h
    obtain ⟨u,_⟩ := hit (fun _ => (false,0))
    exact ⟨u,by simp [hv]⟩
  · have hp := lt_of_le_of_ne (l1_nonneg x) (Ne.symm hx)
    obtain ⟨u,hu⟩ := extend hn hK D hD b hit (unit x) (l1_unit hp)
    refine ⟨u,(mul_le_mul_of_nonneg_right hu hp.le).trans_eq ?_⟩
    unfold project unit
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hx]

theorem achievable_of_grid {n K M : ℕ} (hn : 0<n) (hK : n<K)
    (D : Fin M → Vec n) (hD : ∀ u i, |D u i| ≤ 1) (b : ℝ)
    (hs : 0 ≤ b-2*(n:ℝ)/K)
    (hit : ∀ z : Grid n K, ∃ u, b ≤ project (direction hn z) (D u)) :
    ∃ P : QRAC.Logarithmic.PrivateRAC n M, P.answer=D ∧
      QRAC.Logarithmic.Guarantees P (b-2*(n:ℝ)/K) :=
  QRAC.Logarithmic.achievable_of_support D hD hs (radial_extend hn hK D hD b hit)

theorem log_card_sq_mesh (n : ℕ) (hn : 2≤n) :
    Real.log (Fintype.card (Grid n (n^2)) : ℝ) ≤ 4*(n:ℝ)*Real.log n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-2)]
  have hineq : 2*((n:ℝ)^2+1) ≤ (n:ℝ)^4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (n:ℝ))]
  calc
    _ = (n:ℝ)*Real.log (2*((n:ℝ)^2+1)) := by
      rw [card_grid]; push_cast; rw [Real.log_pow]
    _ ≤ (n:ℝ)*Real.log ((n:ℝ)^4) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hineq) (Nat.cast_nonneg _)
    _ = _ := by rw [Real.log_pow]; push_cast; ring

theorem sq_mesh_cost (n : ℕ) (hn : 2≤n) : 2*(n:ℝ)/(n^2:ℕ) = 2/(n:ℝ) := by
  have h : (n:ℝ)≠0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast; field_simp [h]

#print axioms log_card_sq_mesh
#print axioms achievable_of_grid
end QRAC.LogGrid
