import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

open Filter
open scoped Topology
namespace QRAC.Logarithmic
noncomputable def critical : ℝ := 2 * Real.log 2 / (2 * Real.log 2 - 1)
theorem log_two_den_pos : 0 < 2 * Real.log 2 - 1 := by
  linarith [Real.log_two_gt_d9]
theorem threshold_numeric : (3.5886994 : ℝ) < critical ∧ critical < (3.5886995 : ℝ) := by
  unfold critical
  constructor
  · rw [lt_div_iff₀ log_two_den_pos]
    linarith [Real.log_two_lt_d9]
  · rw [div_lt_iff₀ log_two_den_pos]
    linarith [Real.log_two_gt_d9]
theorem scaledGap (α : ℝ) :
    2 * (α - 1) - α / Real.log 2 =
      ((2 * Real.log 2 - 1) / Real.log 2) * (α - critical) := by
  unfold critical
  have h₁ : Real.log 2 ≠ 0 := by linarith [Real.log_two_gt_d9]
  field_simp [h₁, ne_of_gt log_two_den_pos]
  ring
theorem above_critical_iff (α : ℝ) :
    α / Real.log 2 < 2 * (α - 1) ↔ critical < α := by
  have hlog : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcoef := div_pos log_two_den_pos hlog
  constructor
  · intro h
    have p : 0 < 2 * (α - 1) - α / Real.log 2 := sub_pos.mpr h
    rw [scaledGap] at p
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hcoef).mp p)
  · intro h
    apply sub_pos.mp
    rw [scaledGap]
    exact mul_pos hcoef (sub_pos.mpr h)
theorem below_critical_iff (α : ℝ) :
    2 * (α - 1) < α / Real.log 2 ↔ α < critical := by
  have hlog : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcoef := div_pos log_two_den_pos hlog
  constructor
  · intro h
    have p : 2 * (α - 1) - α / Real.log 2 < 0 := sub_neg.mpr h
    rw [scaledGap] at p
    apply sub_neg.mp
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hcoef.le hn)) p
  · intro h
    apply sub_neg.mp
    rw [scaledGap]
    exact mul_neg_of_pos_of_neg hcoef (sub_neg.mpr h)
theorem eventually_above (α : ℝ) (hc : critical < α)
    (sq classical : ℕ → ℝ)
    (hs : Tendsto sq atTop (𝓝 (α / Real.log 2)))
    (hb : Tendsto classical atTop (𝓝 (2 * (α - 1)))) :
    ∀ᶠ n in atTop, sq n < classical n :=
  Filter.Tendsto.eventually_lt hs hb ((above_critical_iff α).2 hc)
theorem eventually_below (α : ℝ) (hc : α < critical)
    (sq classical : ℕ → ℝ)
    (hs : Tendsto sq atTop (𝓝 (α / Real.log 2)))
    (hb : Tendsto classical atTop (𝓝 (2 * (α - 1)))) :
    ∀ᶠ n in atTop, classical n < sq n :=
  Filter.Tendsto.eventually_lt hb hs ((below_critical_iff α).2 hc)
#print axioms threshold_numeric
#print axioms scaledGap
#print axioms eventually_above
#print axioms eventually_below
end QRAC.Logarithmic
