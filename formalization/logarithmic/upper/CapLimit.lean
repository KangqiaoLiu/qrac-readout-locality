import FiniteConverse
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
/-! General-filter limit of the explicit finite bound: the loss from
completing the residual is negligible compared with √(n ln n). -/
namespace QRAC.LogUpper
open Filter
open scoped Topology
noncomputable section
def trialD (n : ℕ) (c : ℝ) : ℝ := Real.sqrt (2*c*n*Real.log n)
private theorem sqrt_normalize {n C : ℝ} (hn : 0 < n) :
    Real.sqrt (2*(C/n)) = Real.sqrt (2*n*C)/n := by
  calc
    _ = Real.sqrt ((2*n*C)/n^2) := by congr 1; field_simp
    _ = _ := by rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hn.le]
theorem chosenD_ge_one {ι : Type*} {l : Filter ι} (N : ι → ℕ)
    (hN : Tendsto N l atTop) {c : ℝ} (hc : 0<c) :
    ∀ᶠ j in l, 1 ≤ trialD (N j) c := by
  have hN' : Tendsto (fun j => (N j:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hl := (Real.tendsto_log_atTop.comp hN').eventually_ge_atTop 1
  filter_upwards [hN'.eventually_ge_atTop (1/(2*c)),hl] with j hn hlog
  change 1 ≤ Real.log (N j) at hlog
  have hp : 0 < 2*c := by linarith
  have hprod : 1 ≤ 2*c*(N j:ℝ) := by linarith [(div_le_iff₀ hp).mp hn]
  unfold trialD
  apply (Real.le_sqrt (by norm_num) (mul_nonneg (by linarith [hprod]) (by linarith [hlog]))).mpr
  simpa using one_le_mul_of_one_le_of_one_le hprod hlog

theorem cap_limit_of_sparse {ι : Type*} {l : Filter ι} (N M : ι → ℕ)
    (hN : Tendsto N l atTop) (hM : ∀ᶠ j in l, 0<M j) {α c : ℝ}
    (hα : Tendsto (fun j => Real.log (M j)/Real.log (N j)) l (𝓝 α)) (hc : 0<c)
    (hsp : Tendsto (fun j => (sparsity (N j) (M j) (trialD (N j) c):ℝ) *
      Real.log (1+(M j:ℝ)*(2*N j+3)) / N j) l (𝓝 0)) :
    Tendsto (fun j => upperCap (N j) (M j) (trialD (N j) c) /
      Real.sqrt ((N j:ℝ)*Real.log (N j))) l (𝓝 (Real.sqrt (2*c))) := by
  let K (j : ι) := sparsity (N j) (M j) (trialD (N j) c)
  let A (j : ι) : ℝ := 1+(M j:ℝ)*(2*N j+3)
  let R (j : ι) := remainderSize (N j) (M j) (K j)
  have hN' : Tendsto (fun j => (N j:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hNreal := hN'.eventually_gt_atTop 1
  have hlogN : Tendsto (fun j => Real.log (N j)) l atTop := Real.tendsto_log_atTop.comp hN'
  have hbase : Tendsto (fun j => (1+Real.log 2+(K j:ℝ)*Real.log (A j))/(N j)) l (𝓝 0) := by
    have h := (hN'.const_div_atTop (1+Real.log 2)).add hsp
    simpa only [zero_add,add_div,K,A] using h
  have hR : Tendsto (fun j => R j/(N j:ℝ)) l (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (2:ℝ))).mul hbase).sqrt
    simp only [mul_zero,Real.sqrt_zero] at h
    apply h.congr'
    filter_upwards [hNreal] with j hj
    exact sqrt_normalize (by linarith)
  have hLM : Tendsto (fun j => Real.log (4*(M j:ℝ))/Real.log (N j)) l (𝓝 α) := by
    have h := (hlogN.const_div_atTop (Real.log 4)).add hα
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [hM] with j hj
    have hp : 0<(M j:ℝ) := by exact_mod_cast hj
    simp [Real.log_mul (by norm_num : (4:ℝ)≠0) hp.ne', add_div]
  have hloss : Tendsto (fun j => Real.sqrt (2*R j*Real.log (4*M j)) /
      Real.sqrt ((N j:ℝ)*Real.log (N j))) l (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (2:ℝ))).mul hR).mul hLM).sqrt
    simp only [mul_zero,zero_mul,Real.sqrt_zero] at h
    apply h.congr'
    filter_upwards [hNreal] with j hn
    have hp : 0 < (N j:ℝ)*Real.log (N j) := mul_pos (by linarith) (Real.log_pos hn)
    change Real.sqrt (2*(R j / (N j:ℝ)) * (Real.log (4*(M j:ℝ))/Real.log (N j))) = _
    rw [← Real.sqrt_div' _ hp.le]
    congr 1; ring
  have he := (tendsto_const_nhds (x := Real.sqrt (2*c))).add hloss
  rw [add_zero] at he
  apply he.congr'
  filter_upwards [hNreal] with j hn
  have hnl : 0 < (N j:ℝ)*Real.log (N j) := mul_pos (by linarith) (Real.log_pos hn)
  have hsc : 0 < Real.sqrt ((N j:ℝ)*Real.log (N j)) := Real.sqrt_pos.mpr hnl
  unfold upperCap
  rw [add_div]; change Real.sqrt (2*c) + _ = _ + _
  congr 1
  unfold trialD
  rw [show 2*c*(N j:ℝ)*Real.log (N j) = (2*c)*((N j:ℝ)*Real.log (N j)) by ring,
     Real.sqrt_mul (x := 2*c) (by positivity) _, mul_div_cancel_right₀ _ hsc.ne']
end
end QRAC.LogUpper
#print axioms QRAC.LogUpper.cap_limit_of_sparse
