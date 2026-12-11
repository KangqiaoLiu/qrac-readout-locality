import UpperEndpoint
import CapLimit
/-! Convert a cap limit with an arbitrary positive slack to an eventual
bound for *every* protocol, along any diverging sequence or subnet. -/
namespace QRAC.LogUpper
open Filter QRAC.Logarithmic
open scoped Topology
noncomputable section
theorem private_bound_of_cap_limit {ι : Type*} {l : Filter ι} (N M : ι → ℕ)
    (hN : Tendsto N l atTop) (hM : ∀ᶠ j in l, 0<M j) {c γ : ℝ} (hc : 0<c)
    (hcap : Tendsto (fun j => upperCap (N j) (M j) (trialD (N j) c) /
      Real.sqrt ((N j:ℝ)*Real.log (N j))) l (𝓝 (Real.sqrt (2*c))))
    (hγ : Real.sqrt (2*c) < γ) :
    ∀ᶠ j in l, ∀ (P : PrivateRAC (N j) (M j)) (s : ℝ), Guarantees P s →
      s ≤ γ*Real.sqrt (Real.log (N j)/(N j:ℝ)) := by
  have hN' : Tendsto (fun j => (N j:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [hN'.eventually_gt_atTop 1, hM, chosenD_ge_one N hN hc,
    hcap.eventually_lt (tendsto_const_nhds (x := γ)) hγ] with j hn hm hd hu
  intro P s hs
  have hn' : (0:ℝ)<N j := by linarith
  have hn'' : 0<N j := by exact_mod_cast hn'
  have hlog : 0<Real.log (N j) := Real.log_pos hn
  have hnorm : 0 < Real.sqrt ((N j:ℝ)*Real.log (N j)) := Real.sqrt_pos.mpr (mul_pos hn' hlog)
  have he : Real.sqrt ((N j:ℝ)*Real.log (N j)) =
      (N j:ℝ)*Real.sqrt (Real.log (N j)/(N j:ℝ)) := by
    calc
      _ = Real.sqrt ((N j:ℝ)^2*(Real.log (N j)/(N j:ℝ))) := by congr 1; field_simp
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq hn'.le]
  have hb := (div_lt_iff₀ hnorm).mp hu
  have hc' := private_converse hn'' hm P hs _ hd
  apply (le_of_mul_le_mul_left (a := (N j:ℝ)) ?_ hn' : _)
  rw [he] at hb
  nlinarith

theorem choose_upper_slack {α γ : ℝ} (hγ : Real.sqrt (2*(α-1)) < γ) :
    ∃ c : ℝ, 0<c ∧ α-1<c ∧ Real.sqrt (2*c)<γ := by
  have hg : 0<γ := (Real.sqrt_nonneg _).trans_lt hγ
  have hgap := (Real.sqrt_lt' hg).mp hγ
  have hm : max 0 (α-1)<γ^2/2 := max_lt (by positivity) (by linarith)
  obtain ⟨c,hc,hδ⟩ := exists_between hm
  exact ⟨c,(le_max_left _ _).trans_lt hc,(le_max_right _ _).trans_lt hc,
    (Real.sqrt_lt' hg).mpr (by linarith)⟩
end
end QRAC.LogUpper
#print axioms QRAC.LogUpper.private_bound_of_cap_limit
#print axioms QRAC.LogUpper.choose_upper_slack
