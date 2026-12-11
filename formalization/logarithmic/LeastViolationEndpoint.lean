import LeastViolation
import Achievability
import UpperLimit

/-! Exact crossing scale for the first budget permitting a private classical
violation of the square-root benchmark. The converse tests every diverging
subsequence, including the exponent-1 boundary. -/
open Filter
open scoped Topology
namespace QRAC.Logarithmic

theorem least_violating_storage_logarithmic_limit :
    Tendsto (fun n => storageRatio n (leastViolatingStorage n)) atTop (𝓝 critical) := by
  apply least_violating_storage_tendsto_from_estimates
  · intro m a c ha hc0 hc hm
    filter_upwards [eventual_deterministic_achievability m ha hc0 hc hm] with n h
    obtain ⟨_, P, _, hP⟩ := h
    exact ⟨P, hP⟩
  · intro N m a c _ hc hN hm
    have hm' : Tendsto (fun k => Real.log ((2^(m k):ℕ):ℝ) / Real.log (N k:ℝ)) atTop (𝓝 a) := by
      simpa only [storageRatio, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using hm
    exact QRAC.LogUpper.private_upper_eventually N (fun k => 2^(m k)) hN
      (.of_forall fun _ => by positivity) hm' hc

theorem eventually_violating_storage_exists :
    ∀ᶠ n : ℕ in atTop, ∃ m, StrictViolation n m := by
  let a := critical + 1
  have ha : critical < a := by dsimp [a]; linarith
  have ha1 := critical_gt_one.trans ha
  let m := budgetCeil a
  have hm : Tendsto (fun n => storageRatio n (m n)) atTop (𝓝 a) :=
    storageRatio_budgetCeil a (by linarith)
  have hlt : Real.sqrt (a / Real.log 2) < Real.sqrt (2*(a-1)) :=
    (Real.sqrt_lt_sqrt_iff (div_nonneg (by linarith) log_two_pos.le)).mpr
      ((above_critical_iff a).mpr ha)
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have hc0 := (Real.sqrt_nonneg (a / Real.log 2)).trans hc1.le
  have hb := normalized_benchmark_tendsto id m a tendsto_id hm
  filter_upwards [eventual_deterministic_achievability m ha1 hc0 hc2 hm,
      (tendsto_order.1 hb).2 c hc1, eventually_ge_atTop (2:ℕ)] with n hP hbench hn
  obtain ⟨_,P,_,hP⟩ := hP
  exact ⟨m n,P,_,hP,(div_lt_iff₀ (thresholdScale_pos hn)).mp hbench⟩

/-- For all large `n` the value in the limit is an actual, strict operational witness. -/
theorem eventually_least_violating_storage_is_witness :
    ∀ᶠ n : ℕ in atTop, StrictViolation n (leastViolatingStorage n) :=
  eventually_violating_storage_exists.mono fun _ h => leastStorage_spec StrictViolation h

#print axioms least_violating_storage_logarithmic_limit
#print axioms eventually_least_violating_storage_is_witness
end QRAC.Logarithmic
