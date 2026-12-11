import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open Filter Asymptotics
open scoped Topology
namespace QRAC.Logarithmic

noncomputable def lowerScale (n : ℕ) : ℝ := Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
noncomputable def lowerCost (n : ℕ) (b : ℝ) : ℝ :=
  (n : ℝ) * b^2/2 + b * Real.sqrt (24*(n : ℝ)) + 2*(n : ℝ)*b^3

private theorem natCast_top : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private theorem natLog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp natCast_top

private theorem logDivNat_zero :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp natCast_top

theorem lowerScale_zero : Tendsto lowerScale atTop (𝓝 0) := by
  change Tendsto (Real.sqrt ∘ fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0)
  rw [← Real.sqrt_zero]
  exact (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp logDivNat_zero

private theorem natLog_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) :=
  natLog_top.eventually_gt_atTop 0

private theorem nat_gt_one : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) :=
  natCast_top.eventually_gt_atTop 1

private theorem hScalPos (n : ℕ) (hn : 1 < (n : ℝ)) : 0 < lowerScale n :=
  Real.sqrt_pos.2 (div_pos (Real.log_pos hn) (by linarith))

private theorem lowerCost_ratio (β : ℝ) (n : ℕ) (hn : 1 < (n : ℝ)) :
    lowerCost n (β * lowerScale n) / Real.log (n : ℝ) =
      β^2/2 + (β * Real.sqrt 24) / Real.sqrt (Real.log (n : ℝ)) + 2*β^3*lowerScale n := by
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn
  have hroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have hrootln : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.2 hlog
  have hs2 : lowerScale n ^ 2 = Real.log (n : ℝ) / n := Real.sq_sqrt (by positivity)
  have hprod : lowerScale n * Real.sqrt (24*(n : ℝ)) =
      Real.sqrt 24 * Real.sqrt (Real.log (n : ℝ)) := by
    rw [lowerScale, Real.sqrt_div hlog.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)]
    field_simp
  rw [lowerCost, mul_pow, show (β * lowerScale n)^3 = β^3 * lowerScale n^2 * lowerScale n by ring, hs2]
  have hprod' : β * lowerScale n * Real.sqrt (24*(n : ℝ)) =
      β * (Real.sqrt 24 * Real.sqrt (Real.log (n : ℝ))) := by rw [mul_assoc, hprod]
  rw [hprod']
  field_simp
  linear_combination 2 * β * Real.sqrt 24 * (Real.sq_sqrt hlog.le)

theorem lowerCost_ratio_tendsto (β : ℝ) :
    Tendsto (fun n : ℕ => lowerCost n (β*lowerScale n) / Real.log (n : ℝ))
      atTop (𝓝 (β^2/2)) := by
  have hi : Tendsto (fun n : ℕ => (Real.sqrt (Real.log (n:ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp natLog_top)
  have h := (tendsto_const_nhds (x := β^2/2)).add
    (hi.const_mul (β * Real.sqrt 24)) |>.add (lowerScale_zero.const_mul (2*β^3))
  have h' : Tendsto (fun n : ℕ =>
      β^2/2 + (β * Real.sqrt 24) / Real.sqrt (Real.log (n:ℝ)) + 2*β^3*lowerScale n)
      atTop (𝓝 (β^2/2)) := by simpa [div_eq_mul_inv] using h
  exact h'.congr' (nat_gt_one.mono fun n hn => (lowerCost_ratio β n hn).symm)

theorem lower_grid_error :
    (fun n : ℕ => (1 : ℝ)/(n : ℝ)) =o[atTop] lowerScale := by
  apply (Asymptotics.isLittleO_iff_tendsto' (nat_gt_one.mono fun n hn h0 =>
    False.elim ((hScalPos n hn).ne' h0))).mpr
  have htop : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ) * Real.log (n:ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (natCast_top.atTop_mul_atTop₀ natLog_top)
  refine (tendsto_inv_atTop_zero.comp htop).congr' (nat_gt_one.mono fun n hn => ?_)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hn1 : 0 < Real.sqrt (n : ℝ) := by positivity
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos hn
  have hlns : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.2 hln
  change (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))⁻¹ = (1 : ℝ)/(n : ℝ) / lowerScale n
  rw [Real.sqrt_mul hn0.le, lowerScale, Real.sqrt_div hln.le]
  field_simp
  nlinarith [Real.sq_sqrt hn0.le]

private theorem grid_exponent_ratio :
    Tendsto (fun n : ℕ => (Real.log 96 + Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) /
      Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hInv : Tendsto (fun n : ℕ => (Real.log (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp natLog_top
  have hLL : Tendsto (fun n : ℕ => (Real.log (Real.log (n:ℝ)) / Real.log (n:ℝ)))
      atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp natLog_top
  have h := (hInv.const_mul (Real.log 96)).add (tendsto_const_nhds (x := (1 : ℝ))) |>.add hLL
  have h' : Tendsto (fun n : ℕ => Real.log 96 / Real.log (n:ℝ) + 1 +
        Real.log (Real.log (n:ℝ)) / Real.log (n:ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using h
  refine h'.congr' (natLog_pos.mono fun n hn => ?_)
  dsimp only
  rw [add_div, add_div, div_self hn.ne']

theorem lower_exponent_slack (m : ℕ → ℕ) {α β : ℝ} (hα : 1 < α) (hβ : 0 ≤ β)
    (hβα : β < Real.sqrt (2*(α - 1)))
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) * Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 α)) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)*Real.log (2*((n : ℝ)^2+1)) <
      (2 : ℝ)^(m n) * Real.exp (-(lowerCost n (β*lowerScale n))) / 24 := by
  have hgap : 1 < α - β^2/2 := by
    have hr : 0 ≤ 2 * (α - 1) := by linarith
    have hsq := Real.sq_sqrt hr
    have hh := mul_pos (sub_pos.mpr hβα) (add_pos_of_pos_of_nonneg
      (lt_of_le_of_lt hβ hβα) hβ)
    nlinarith
  have hr := hm.sub (lowerCost_ratio_tendsto β)
  have hcmp : ∀ᶠ n : ℕ in atTop,
      (Real.log 96 + Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ) <
       (m n : ℝ)*Real.log 2 / Real.log (n : ℝ) - lowerCost n (β*lowerScale n) / Real.log (n : ℝ) :=
    grid_exponent_ratio.eventually_lt hr hgap
  have hN : ∀ᶠ n : ℕ in atTop, 2 ≤ (n : ℝ) := natCast_top.eventually_ge_atTop 2
  filter_upwards [hcmp,hN] with n hn h2
  have hnn : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  rw [← sub_div, div_lt_div_iff_of_pos_right hlog] at hn
  have hex := Real.exp_lt_exp.mpr hn
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 96),
    Real.exp_log hnn, Real.exp_log hlog, sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hex
  have hp : 2*((n : ℝ)^2+1) ≤ (n : ℝ)^4 := by
    have hz : 4 ≤ (n : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show (0 : ℝ) ≤ n+2 by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show (0:ℝ) ≤ (n:ℝ)^2+2 by positivity)]
  have hl : Real.log (2*((n : ℝ)^2+1)) ≤ 4*Real.log (n : ℝ) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using (Real.log_le_log (by positivity) hp)
  have hm := mul_le_mul_of_nonneg_left hl hnn.le
  linarith

theorem lowerBias_eventually_between (β : ℝ) (hβ : 0 ≤ β) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ β * lowerScale n ∧ β * lowerScale n ≤ 1/2 := by
  have h := lowerScale_zero.const_mul β
  simp only [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn
  exact ⟨mul_nonneg hβ (Real.sqrt_nonneg _), hn.le⟩

theorem lowerGrid_eventually_le {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C / (n:ℝ) ≤ δ * lowerScale n := by
  by_cases hz : C=0
  · subst C
    exact Filter.Eventually.of_forall (fun n => by
      rw [zero_div]; exact mul_nonneg hδ.le (Real.sqrt_nonneg _))
  · have hpos : 0<C := lt_of_le_of_ne hC (Ne.symm hz)
    have he := lower_grid_error.bound (div_pos hδ hpos)
    filter_upwards [he] with n hn
    have h1 : 0 ≤ (1:ℝ)/(n:ℝ) := by positivity
    have h2 : 0 ≤ lowerScale n := Real.sqrt_nonneg _
    simp only [Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2] at hn
    have hadd := mul_le_mul_of_nonneg_left hn hC
    calc
      C/(n:ℝ) = C*(1/(n:ℝ)) := by ring
      _ ≤ C*(δ/C*lowerScale n) := hadd
      _ = δ*lowerScale n := by field_simp

#print axioms lower_exponent_slack
#print axioms lower_grid_error
#print axioms lowerGrid_eventually_le
#print axioms lowerBias_eventually_between
end QRAC.Logarithmic
