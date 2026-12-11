import UpperLimitBridge
import SparsityLimit
/-! Sharp asymptotic converse for arbitrary fractional decoders and private
randomized encoders along any diverging sequence of blocklengths. -/
namespace QRAC.LogUpper
open Filter QRAC.Logarithmic
open scoped Topology
noncomputable section
theorem private_upper_eventually {ι : Type*} {l : Filter ι} (N M : ι → ℕ)
    (hN : Tendsto N l atTop) (hM : ∀ᶠ j in l, 0<M j) {α γ : ℝ}
    (hα : Tendsto (fun j => Real.log (M j)/Real.log (N j)) l (𝓝 α))
    (hγ : Real.sqrt (2*(α-1)) < γ) :
    ∀ᶠ j in l, ∀ (P : PrivateRAC (N j) (M j)) (s : ℝ), Guarantees P s →
      s ≤ γ*Real.sqrt (Real.log (N j)/(N j:ℝ)) := by
  obtain ⟨c,hc,hgap,hcγ⟩ := choose_upper_slack hγ
  exact private_bound_of_cap_limit N M hN hM hc
    (cap_limit_of_sparse N M hN hM hα hc (sparsity_log_tendsto N M hN hM hα hc hgap)) hcγ
end
end QRAC.LogUpper
#print axioms QRAC.LogUpper.private_upper_eventually
