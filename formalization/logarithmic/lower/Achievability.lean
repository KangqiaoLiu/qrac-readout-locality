import FiniteAchieve
import LowerSlack

/-! Every witness is a single deterministic decoder table, with stochastic
encoding and a pointwise guarantee for every input and coordinate. -/
open Filter
open scoped Topology
namespace QRAC.Logarithmic
set_option autoImplicit false

theorem eventual_deterministic_achievability (m : ℕ → ℕ) {α γ : ℝ}
    (hα : 1 < α) (hγ : 0 ≤ γ) (hγc : γ < Real.sqrt (2*(α-1)))
    (hm : Tendsto (fun n : ℕ => (m n : ℝ)*Real.log 2 / Real.log (n:ℝ)) atTop (𝓝 α)) :
    ∀ᶠ n : ℕ in atTop, ∃ (C : Fin (2^m n)→Fin n→Bool) (P : PrivateRAC n (2^m n)),
      P.answer = (fun j k => QRAC.LogLower.sign (C j k)) ∧ Guarantees P (γ*lowerScale n) := by
  let β := (γ+Real.sqrt (2*(α-1)))/2
  have hγβ : γ < β := by dsimp [β]; linarith
  have hβ : 0 ≤ β := hγ.trans hγβ.le
  have hβc : β < Real.sqrt (2*(α-1)) := by dsimp [β]; linarith
  have hS := lower_exponent_slack m hα hβ hβc hm
  have hB := lowerBias_eventually_between β hβ
  have hE := lowerGrid_eventually_le (C:=2) (δ:=β-γ) (by norm_num) (sub_pos.mpr hγβ)
  filter_upwards [hS,hB,hE,eventually_ge_atTop (2:ℕ)] with n hn hb hmsh hn2
  have hs : 0 ≤ γ*lowerScale n := mul_nonneg hγ (Real.sqrt_nonneg _)
  apply QRAC.LogGrid.finite_achieve hn2 (β*lowerScale n) (γ*lowerScale n) hb.1 hb.2 hs
  · linarith
  · simpa only [Nat.cast_pow,Nat.cast_ofNat,lowerCost,QRAC.LogLower.logMajorant,QRAC.LogLower.aCut] using hn

#print axioms eventual_deterministic_achievability
end QRAC.Logarithmic
