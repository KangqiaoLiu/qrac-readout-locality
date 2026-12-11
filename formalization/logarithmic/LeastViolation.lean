import PrivateRAC
import PositiveBiasDimension
import Threshold
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.Topology.Sequences
import Mathlib.Tactic

open Filter
open scoped Topology
namespace QRAC.Logarithmic

/-- A true violation requires one protocol attaining a strictly larger actual bias. -/
def StrictViolation (n m : ℕ) : Prop :=
  ∃ (P : PrivateRAC n (2^m)) (s : ℝ), Guarantees P s ∧ Real.sqrt ((m:ℝ)/n) < s

/-- The minimum is an actual witness, not a cutoff defined by upward closure. -/
noncomputable def leastStorage (V : ℕ → ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, V n m then Nat.find h else n+1

noncomputable def leastViolatingStorage := leastStorage StrictViolation

theorem leastStorage_spec (V : ℕ → ℕ → Prop) {n : ℕ} (h : ∃ m, V n m) :
    V n (leastStorage V n) := by
  classical
  simpa only [leastStorage, dite_eq_left h] using Nat.find_spec h

theorem leastStorage_le (V : ℕ → ℕ → Prop) {n m : ℕ} (h : V n m) :
    leastStorage V n ≤ m := by
  classical
  have E : ∃ m, V n m := ⟨m, h⟩
  simpa only [leastStorage, dite_eq_left E] using Nat.find_min' E h

/-- Minimum of a possibly nonmonotone family. To rule out an infinitely
subcritical minimum, extract compactly a convergent subsequence of genuine
violators and apply the subcritical sequence test at its actual limit. -/
theorem least_threshold_from_sequence_tests (V : ℕ → ℕ → Prop)
    (R : ℕ → ℕ → ℝ) (a₀ crit : ℝ)
    (mono : ∀ᶠ n in atTop, Monotone (R n))
    (floor : ∀ᶠ n in atTop, ∀ m, V n m → a₀ ≤ R n m)
    (above : ∀ a > crit, ∃ m : ℕ → ℕ,
      Tendsto (fun n => R n (m n)) atTop (𝓝 a) ∧ ∀ᶠ n in atTop, V n (m n))
    (below : ∀ (N m : ℕ → ℕ) (a : ℝ), a₀ ≤ a → a < crit →
      Tendsto N atTop atTop → Tendsto (fun k => R (N k) (m k)) atTop (𝓝 a) →
      ∀ᶠ k in atTop, ¬ V (N k) (m k)) :
    Tendsto (fun n => R n (leastStorage V n)) atTop (𝓝 crit) := by
  have hExist : ∀ᶠ n in atTop, ∃ m, V n m := by
    obtain ⟨m, _, hm⟩ := above (crit+1) (by linarith)
    exact hm.mono fun n hn => ⟨m n, hn⟩
  have hActual : ∀ᶠ n in atTop, V n (leastStorage V n) :=
    hExist.mono fun _ => leastStorage_spec V
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    by_contra hn
    have hfreq : ∃ᶠ n in atTop, R n (leastStorage V n) ∈ Set.Icc a₀ b ∧ V n (leastStorage V n) := by
      have hf : ∃ᶠ n in atTop, ¬ b < R n (leastStorage V n) := by
        simpa only [Filter.Frequently, not_not] using hn
      exact (hf.and_eventually (floor.and hActual)).mono
        (fun n ⟨hnot, hflo, hact⟩ => ⟨⟨hflo _ hact, le_of_not_gt hnot⟩, hact⟩)
    obtain ⟨N, Nmono, hN⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨a, ha, u, umono, hu⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc a₀ b)).tendsto_subseq (fun k => (hN k).1)
    have hE := below (N ∘ u) (fun k => leastStorage V (N (u k))) a
      ha.1 (ha.2.trans_lt hb) (Nmono.tendsto_atTop.comp umono.tendsto_atTop) hu
    obtain ⟨k, hbad⟩ := hE.exists
    exact hbad (hN (u k)).2
  · intro b hb
    obtain ⟨a, ha,hb'⟩ := exists_between hb
    obtain ⟨m, ht, hv⟩ := above a ha
    filter_upwards [mono, hv, (tendsto_order.1 ht).2 b hb'] with n hm hV hR
    exact (hm (leastStorage_le V hV)).trans_lt hR

noncomputable def storageRatio (n m : ℕ) : ℝ := (m:ℝ) * Real.log 2 / Real.log (n:ℝ)

/-- A supply of integer budgets converging to any nonnegative storage exponent. -/
noncomputable def budgetCeil (a : ℝ) (n : ℕ) : ℕ := ⌈a * Real.log (n:ℝ) / Real.log 2⌉₊

theorem log_two_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]

theorem storageRatio_budgetCeil (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n => storageRatio n (budgetCeil a n)) atTop (𝓝 a) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => a + Real.log 2 / Real.log (n:ℝ)) atTop (𝓝 a) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.add (hlog.inv_tendsto_atTop.const_mul (Real.log 2))
  have hb : ∀ᶠ n in atTop, a ≤ storageRatio n (budgetCeil a n) ∧
      storageRatio n (budgetCeil a n) ≤ a + Real.log 2 / Real.log (n:ℝ) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hl := Real.log_pos hn'
    let x := a * Real.log (n:ℝ) / Real.log 2
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hc : x ≤ (budgetCeil a n : ℝ) := Nat.le_ceil x
    have hd : (budgetCeil a n : ℝ) ≤ x+1 := (Nat.ceil_lt_add_one hx).le
    have he : x * Real.log 2 = a * Real.log (n:ℝ) := div_mul_cancel₀ _ log_two_pos.ne'
    constructor
    · apply (le_div_iff₀ hl).2
      simpa only [he] using mul_le_mul_of_nonneg_right hc log_two_pos.le
    · apply (div_le_iff₀ hl).2
      calc
        _ ≤ (x+1) * Real.log 2 := mul_le_mul_of_nonneg_right hd log_two_pos.le
        _ = _ := by rw [add_mul,he]; field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hb.mono fun _ => And.left) (hb.mono fun _ => And.right)

theorem eventual_storageRatio_mono : ∀ᶠ n in atTop, Monotone (storageRatio n) := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  exact fun a b h => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) log_two_pos.le) (Real.log_pos hn').le

/-- The usual full-cube dimension obstruction 2^m≥n+1 prevents boundary
subsequences below exponent 1. This calculation uses only the cardinal bound. -/
theorem one_le_storageRatio_of_card {n m : ℕ} (hn : 2 ≤ n) (hcard : n+1 ≤ 2^m) :
    1 ≤ storageRatio n m := by
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have hp : (n:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast (show n ≤ 2^m by omega)
  have hlog := Real.log_le_log (by linarith : (0:ℝ)<n) hp
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos hn')).2 (by simpa using hlog)

/-! Comparing a sharp normalized estimate with the operational square-root benchmark. -/
noncomputable def thresholdScale (n : ℕ) : ℝ := Real.sqrt (Real.log (n : ℝ) / n)
noncomputable def thresholdBenchmark (n m : ℕ) : ℝ := Real.sqrt ((m : ℝ) / n)

theorem thresholdScale_pos {n : ℕ} (hn : 2 ≤ n) : 0 < thresholdScale n := by
  have h : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  exact Real.sqrt_pos.2 (div_pos (Real.log_pos h) (by linarith))

theorem normalized_benchmark {n m : ℕ} (hn : 2 ≤ n) :
    thresholdBenchmark n m / thresholdScale n = Real.sqrt (storageRatio n m / Real.log 2) := by
  have h : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  unfold thresholdBenchmark thresholdScale storageRatio
  rw [← Real.sqrt_div (by positivity : 0 ≤ (m : ℝ) / n)]
  congr 1
  field_simp [show (n:ℝ) ≠ 0 by linarith, (Real.log_pos h).ne', log_two_pos.ne']

theorem normalized_benchmark_tendsto (N m : ℕ → ℕ) (a : ℝ)
    (hN : Tendsto N atTop atTop)
    (ha : Tendsto (fun k => storageRatio (N k) (m k)) atTop (𝓝 a)) :
    Tendsto (fun k => thresholdBenchmark (N k) (m k) / thresholdScale (N k)) atTop
      (𝓝 (Real.sqrt (a / Real.log 2))) := by
  apply ((ha.div_const (Real.log 2)).sqrt).congr'
  filter_upwards [(tendsto_atTop.1 hN) 2] with k hk
  exact (normalized_benchmark hk).symm

theorem critical_gt_one : 1 < critical := by linarith [threshold_numeric.1]

/-- Exact asymptotic location of the first operational violation, from the sharp lower
and upper estimates. The upper estimate must also hold along sequences whose exponent
tends to 1.  Neither the statement nor the proof assumes violations are upward closed. -/
theorem least_violating_storage_tendsto_from_estimates
    (lower : ∀ (m : ℕ → ℕ) (a c : ℝ), 1 < a → 0 ≤ c →
      c < Real.sqrt (2*(a-1)) →
      Tendsto (fun n => storageRatio n (m n)) atTop (𝓝 a) →
      ∀ᶠ n in atTop, ∃ P : PrivateRAC n (2^(m n)), Guarantees P (c * thresholdScale n))
    (upper : ∀ (N m : ℕ → ℕ) (a c : ℝ), 1 ≤ a → Real.sqrt (2*(a-1)) < c →
      Tendsto N atTop atTop →
      Tendsto (fun k => storageRatio (N k) (m k)) atTop (𝓝 a) →
      ∀ᶠ k in atTop, ∀ (P : PrivateRAC (N k) (2^(m k))) (s : ℝ),
        Guarantees P s → s ≤ c * thresholdScale (N k)) :
    Tendsto (fun n => storageRatio n (leastViolatingStorage n)) atTop (𝓝 critical) := by
  apply least_threshold_from_sequence_tests StrictViolation storageRatio 1 critical
    eventual_storageRatio_mono
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn m hm
    obtain ⟨P, s, h, hs⟩ := hm
    exact one_le_storageRatio_of_card hn (positive_bias_dimension P
      ((Real.sqrt_nonneg _).trans_lt hs) h)
  · intro a ha
    have ha1 := critical_gt_one.trans ha
    have hlt : Real.sqrt (a / Real.log 2) < Real.sqrt (2*(a-1)) :=
      (Real.sqrt_lt_sqrt_iff (div_nonneg (by linarith) log_two_pos.le)).mpr
        ((above_critical_iff a).mpr ha)
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    have hc0 := (Real.sqrt_nonneg (a / Real.log 2)).trans hc1.le
    let m := budgetCeil a
    have hm : Tendsto (fun n => storageRatio n (m n)) atTop (𝓝 a) :=
      storageRatio_budgetCeil a (by linarith)
    refine ⟨m, hm, ?_⟩
    have hb := normalized_benchmark_tendsto id m a tendsto_id hm
    filter_upwards [lower m a c ha1 hc0 hc2 hm,
      (tendsto_order.1 hb).2 c hc1, eventually_ge_atTop (2:ℕ)] with n hP hbench hn
    obtain ⟨P,hP⟩ := hP
    refine ⟨P, _, hP, ?_⟩
    exact (div_lt_iff₀ (thresholdScale_pos hn)).mp hbench
  · intro N m a ha hac hN hm
    have hlt : Real.sqrt (2*(a-1)) < Real.sqrt (a / Real.log 2) :=
      (Real.sqrt_lt_sqrt_iff (by linarith)).mpr ((below_critical_iff a).mpr hac)
    obtain ⟨c, hc1,hc2⟩ := exists_between hlt
    have hb := normalized_benchmark_tendsto N m a hN hm
    filter_upwards [upper N m a c ha hc1 hN hm,
      (tendsto_order.1 hb).1 c hc2, (tendsto_atTop.1 hN) 2] with k hu hbench hn
    rintro ⟨P,s,hP,hs⟩
    exact (not_lt_of_ge (hu P s hP)) <|
      ((lt_div_iff₀ (thresholdScale_pos hn)).mp hbench).trans hs

#print axioms leastStorage_spec
#print axioms least_threshold_from_sequence_tests
#print axioms storageRatio_budgetCeil
#print axioms one_le_storageRatio_of_card
#print axioms normalized_benchmark_tendsto
#print axioms least_violating_storage_tendsto_from_estimates
end QRAC.Logarithmic
