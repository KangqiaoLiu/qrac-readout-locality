import FiniteConverse
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
open Filter Asymptotics
open scoped Topology
namespace QRAC.LogUpper
/-- The sparse-label overhead per input bit tends to zero for the strict cutoff c>α−1. -/
theorem sparsity_log_tendsto {ι : Type*} {l : Filter ι} (N M : ι → ℕ)
    (hN : Tendsto N l atTop) (hM : ∀ᶠ j in l, 0<M j) {α c : ℝ}
    (hα : Tendsto (fun j => Real.log (M j:ℝ)/Real.log (N j:ℝ)) l (𝓝 α))
    (hc : 0<c) (hgap : α-1<c) :
    Tendsto (fun j => (sparsity (N j) (M j) (Real.sqrt (2*c*(N j:ℝ)*Real.log (N j:ℝ))):ℝ) *
      Real.log (1+(M j:ℝ)*(2*(N j:ℝ)+3)) / (N j:ℝ)) l (𝓝 0) := by
  let a := (α + (c+1))/2
  let C := |a|+3
  have hC : 0<C := by dsimp [C]; positivity
  have haa : α<a := by dsimp [a]; linarith
  have hq : 0<1+c-a := by dsimp [a]; linarith
  have hNr : Tendsto (fun j => (N j:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hpow : Tendsto (fun j => Real.log (N j:ℝ) / ((N j:ℝ)^(1+c-a))) l (𝓝 0) :=
    (isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero.comp hNr
  have hid : Tendsto (fun j => Real.log (N j:ℝ) / (N j:ℝ)) l (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hNr
  have hfinal : Tendsto (fun j => (4*C)*(Real.log (N j:ℝ)/((N j:ℝ)^(1+c-a)))+
      C*(Real.log (N j:ℝ)/(N j:ℝ))) l (𝓝 0) := by
    simpa using (hpow.const_mul (4*C)).add (hid.const_mul C)
  apply squeeze_zero' _ _ hfinal
  · filter_upwards with j
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  · filter_upwards [hNr.eventually_ge_atTop 6,hM,hα.eventually (gt_mem_nhds haa)] with j hn hm har
    let x : ℝ := (N j:ℝ)
    let y : ℝ := (M j:ℝ)
    change 6≤x at hn
    have hx : 0<x := by linarith
    have hy1 : 1≤y := by dsimp [y]; exact_mod_cast (show 1 ≤ M j by omega)
    have hy : 0<y := by linarith
    have hl : 0<Real.log x := Real.log_pos (by linarith)
    have hya : Real.log y < a*Real.log x := (div_lt_iff₀ hl).mp har
    have hypow : y ≤ x^a := by
      rw [Real.rpow_def_of_pos hx a, ← Real.exp_log hy]
      exact (Real.exp_le_exp.mpr (by simpa [mul_comm] using hya.le))
    have hmul : y*Real.exp (-(Real.sqrt (2*c*x*Real.log x))^2/(2*x)) ≤ x^(a-c) := by
      rw [Real.sq_sqrt (by positivity), show -(2*c*x*Real.log x)/(2*x) = Real.log x*(-c) by field_simp,
          ← Real.rpow_def_of_pos hx, sub_eq_add_neg,Real.rpow_add hx a (-c)]
      exact mul_le_mul_of_nonneg_right hypow (Real.rpow_nonneg hx.le _)
    have hsp : (sparsity (N j) (M j) (Real.sqrt (2*c*x*Real.log x)):ℝ) ≤ 4*x^(a-c)+1 := by
      have ht : 0 ≤ 4*y*Real.exp (-(Real.sqrt (2*c*x*Real.log x))^2/(2*x)) := by positivity
      have hz := (Nat.ceil_lt_add_one ht).le
      change (⌈4*y*Real.exp (-(Real.sqrt (2*c*x*Real.log x))^2/(2*x))⌉₊:ℝ) ≤ _
      linarith
    have hrlog : Real.log (1+y*(2*x+3)) ≤ C*Real.log x := by
      have hfac : 1+y*(2*x+3) ≤ 6*y*x := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hn)]
      have h := Real.log_le_log (by positivity : 0<1+y*(2*x+3)) hfac
      rw [Real.log_mul (by positivity) hx.ne',Real.log_mul (by norm_num) hy.ne'] at h
      have h6 := Real.log_le_log (by norm_num : (0:ℝ)<6) hn
      dsimp [C]
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self a) hl.le]
    have hnon : 0 ≤ Real.log (1+y*(2*x+3)) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hmp := mul_le_mul hsp hrlog hnon (show 0 ≤ 4*x^(a-c)+1 by positivity)
    have hp : x^(a-c) * x^(1+c-a) = x := by
      rw [← Real.rpow_add hx,show a-c+(1+c-a)=1 by ring,Real.rpow_one]
    change _ / x ≤ _
    apply (div_le_div_of_nonneg_right hmp hx.le).trans_eq
    change (4*x^(a-c)+1)*(C*Real.log x)/x =
      4*C*(Real.log x/x^(1+c-a)) + C*(Real.log x/x)
    field_simp [hx.ne',(Real.rpow_pos_of_pos hx (1+c-a)).ne']
    nlinarith only [hp]
#print axioms sparsity_log_tendsto
end QRAC.LogUpper
