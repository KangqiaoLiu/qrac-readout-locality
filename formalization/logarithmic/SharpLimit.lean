import OptimalBias
import OptimalGlue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

open Filter
open scoped Topology BigOperators
namespace QRAC.Logarithmic

/-- Converts uniform converse and deterministic achievability estimates into
convergence of the operational optima. -/
theorem operational_sharp_limit_from_bounds {A : Type*} {l : Filter A}
    (n m : A → ℕ) (scale : A → ℝ) (b : ℝ) (hb : 0 < b)
    (hn : ∀ᶠ a in l, 0 < n a)
    (hpos : ∀ᶠ a in l, 0 < scale a)
    (hl : ∀ c, 0 < c → c < b →
      ∀ᶠ a in l, ∃ P : PrivateRAC (n a) (2^(m a)),
        (∀ u i, P.answer u i = -1 ∨ P.answer u i = 1) ∧
        Guarantees P (c * scale a))
    (hu : ∀ c > b, ∀ᶠ a in l, ∀ (P : PrivateRAC (n a) (2^(m a))) (s : ℝ),
      Guarantees P s → s ≤ c * scale a) :
    Tendsto (fun a => opt (n a) (m a) / scale a) l (𝓝 b) ∧
    Tendsto (fun a => optDet (n a) (m a) / scale a) l (𝓝 b) := by
  apply sup_bias_limit_from_bounds
    (fun a => achievable (n a) (m a)) (fun a => achievableDet (n a) (m a)) scale b
    hpos (fun a => achievableDet_subset (n a) (m a))
    (hn.mono fun _ ha => achievable_bddAbove ha)
  · intro c hc
    have hmax : max c 0 < b := max_lt hc hb
    obtain ⟨d, hcd, hdb⟩ := exists_between hmax
    have hd : 0 < d := (le_max_right c 0).trans_lt hcd
    have hcd' : c ≤ d := (le_max_left c 0).trans hcd.le
    filter_upwards [hl d hd hdb, hpos] with a h hp
    obtain ⟨P, hP, hs⟩ := h
    exact ⟨P, hP, fun x i => (mul_le_mul_of_nonneg_right hcd' hp.le).trans (hs x i)⟩
  · intro c hc
    filter_upwards [hu c hc] with a ha
    rintro s ⟨P, hs⟩
    exact ha P s hs

theorem natural_logarithmic_scale_eventually_positive {A : Type*} {l : Filter A}
    (n : A → ℕ) (hn : Tendsto n l atTop) :
    ∀ᶠ a in l, 0 < Real.sqrt (Real.log (n a) / (n a)) := by
  filter_upwards [(tendsto_atTop.1 hn) 2] with a ha
  have h : (1 : ℝ) < n a := by exact_mod_cast (show 1 < n a by omega)
  exact Real.sqrt_pos.2 (div_pos (Real.log_pos h) (by linarith))

#print axioms operational_sharp_limit_from_bounds
#print axioms natural_logarithmic_scale_eventually_positive

end QRAC.Logarithmic
