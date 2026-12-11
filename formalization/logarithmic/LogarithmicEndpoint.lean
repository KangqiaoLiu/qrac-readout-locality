import SharpLimit
import Achievability

open Filter
open scoped Topology
namespace QRAC.Logarithmic

theorem operational_logarithmic_limit_from_converse
    (m : ℕ → ℕ) {α : ℝ} (hα : 1 < α)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ)*Real.log 2 / Real.log (n:ℝ)) atTop (𝓝 α))
    (hu : ∀ c > Real.sqrt (2*(α-1)), ∀ᶠ n : ℕ in atTop,
      ∀ (P : PrivateRAC n (2^(m n))) (s : ℝ), Guarantees P s → s ≤ c * lowerScale n) :
    Tendsto (fun n => opt n (m n) / lowerScale n) atTop (𝓝 (Real.sqrt (2*(α-1)))) ∧
    Tendsto (fun n => optDet n (m n) / lowerScale n) atTop (𝓝 (Real.sqrt (2*(α-1)))) := by
  refine operational_sharp_limit_from_bounds id m lowerScale _ (Real.sqrt_pos.2 (by linarith))
    (eventually_gt_atTop 0) (natural_logarithmic_scale_eventually_positive id tendsto_id) ?_ hu
  intro c hc hcb
  filter_upwards [eventual_deterministic_achievability m hα hc.le hcb hm] with n hn
  obtain ⟨C, P, hP, hg⟩ := hn
  refine ⟨P, ?_, hg⟩
  intro u i
  rw [hP]
  by_cases h : C u i = true <;> simp [QRAC.LogLower.sign, h]

#print axioms operational_logarithmic_limit_from_converse
end QRAC.Logarithmic
