import LogarithmicEndpoint
import UpperLimit

open Filter
open scoped Topology
namespace QRAC.Logarithmic

theorem operational_logarithmic_limit
    (m : ℕ → ℕ) {α : ℝ} (hα : 1 < α)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ)*Real.log 2 / Real.log (n:ℝ)) atTop (𝓝 α)) :
    Tendsto (fun n => opt n (m n) / lowerScale n) atTop (𝓝 (Real.sqrt (2*(α-1)))) ∧
    Tendsto (fun n => optDet n (m n) / lowerScale n) atTop (𝓝 (Real.sqrt (2*(α-1)))) := by
  apply operational_logarithmic_limit_from_converse m hα hm
  intro c hc
  have hm' : Tendsto (fun n : ℕ => Real.log ((2^(m n) : ℕ) : ℝ) / Real.log (n:ℝ)) atTop (𝓝 α) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using hm
  exact QRAC.LogUpper.private_upper_eventually id (fun n => 2^(m n))
    tendsto_id (.of_forall fun n => by positivity) hm' hc

#print axioms operational_logarithmic_limit
end QRAC.Logarithmic
