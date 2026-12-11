import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

open Filter
open scoped Topology

namespace QRAC.Logarithmic

theorem sup_bias_limit_from_bounds {A : Type*} {l : Filter A}
    (S D : A → Set ℝ) (scale : A → ℝ) (b : ℝ)
    (hpos : ∀ᶠ a in l, 0 < scale a)
    (hsub : ∀ a, D a ⊆ S a)
    (hBdd : ∀ᶠ a in l, BddAbove (S a))
    (hl : ∀ c < b, ∀ᶠ a in l, (c * scale a) ∈ D a)
    (hu : ∀ c > b, ∀ᶠ a in l, ∀ t ∈ S a, t ≤ c * scale a) :
    Tendsto (fun a => sSup (S a) / scale a) l (𝓝 b) ∧
    Tendsto (fun a => sSup (D a) / scale a) l (𝓝 b) := by
  have lower (c : ℝ) (hc : c < b) :
      ∀ᶠ a in l, c < sSup (D a) / scale a := by
    obtain ⟨d, hcd, hdb⟩ := exists_between hc
    filter_upwards [hl d hdb, hpos, hBdd] with a ha hp hb
    have hd : d * scale a ≤ sSup (D a) := le_csSup (hb.mono (hsub a)) ha
    exact hcd.trans_le ((le_div_iff₀ hp).mpr hd)
  have order : ∀ᶠ a in l, sSup (D a) / scale a ≤ sSup (S a) / scale a := by
    filter_upwards [hl (b-1) (by linarith), hpos, hBdd] with a ha hp hb
    exact div_le_div_of_nonneg_right (csSup_le_csSup hb ⟨_, ha⟩ (hsub a)) hp.le
  have upper (c : ℝ) (hc : b < c) :
      ∀ᶠ a in l, sSup (S a) / scale a < c := by
    obtain ⟨d, hbd, hdc⟩ := exists_between hc
    filter_upwards [hu d hbd, hl (b-1) (by linarith), hpos] with a ha hD hp
    have hd : sSup (S a) ≤ d * scale a := csSup_le ⟨_, hsub a hD⟩ ha
    exact ((div_le_iff₀ hp).mpr hd).trans_lt hdc
  refine ⟨tendsto_order.2 ⟨?_, upper⟩, tendsto_order.2 ⟨lower, ?_⟩⟩
  · intro c hc
    filter_upwards [lower c hc, order] with a ha hab
    exact ha.trans_le hab
  · intro c hc
    filter_upwards [upper c hc, order] with a ha hab
    exact hab.trans_lt ha

#print axioms sup_bias_limit_from_bounds

end QRAC.Logarithmic
