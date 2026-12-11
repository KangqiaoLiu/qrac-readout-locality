import DecoderRows
/-! Assemble optimized row tails and the diameter estimate. -/
namespace QRAC.LogUpper
open Finset
open scoped BigOperators
noncomputable section
theorem count_all_deviations {n M : ℕ} (hn : 0 < n)
    (v : Fin M → Fin n → ℝ) (hv : ∀ u i, |v u i| ≤ 1)
    (D : ℝ) (hD : 1 ≤ D) (K : ℕ)
    (hK : 4*(M:ℝ)*Real.exp (-(D^2)/(2*n)) ≤ (K:ℝ)+1) :
    2 * (∑ u : Fin M, ((univ : Finset (Word n)).filter
     (fun x => label (v u) (hv u) D hD x ≠ central n)).card) ≤
     (K+1) * Fintype.card (Word n) := by
  classical
  have hsum : (∑ u : Fin M, (((univ : Finset (Word n)).filter
      (fun x => label (v u) (hv u) D hD x ≠ central n)).card:ℝ)) ≤
      M*(2*(2:ℝ)^n*Real.exp (-(D^2)/(2*n))) := calc
    _ ≤ ∑ _u : Fin M, 2*(2:ℝ)^n*Real.exp (-(D^2)/(2*n)) :=
      Finset.sum_le_sum fun u _ => noncentral_count hn (v u) (hv u) D hD
    _ = _ := by simp
  have hmul := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ (2:ℝ)^n)
  have h' : 2*(∑ u : Fin M, (((univ : Finset (Word n)).filter
      (fun x => label (v u) (hv u) D hD x ≠ central n)).card:ℝ)) ≤
       ((K:ℝ)+1)*(2:ℝ)^n := by linarith
  have hc : Fintype.card (Word n)=2^n := by simp [Word]
  rw [hc]; exact_mod_cast h'
theorem signing_from_family {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (v : Fin M → Fin n → ℝ) (hv : ∀ u i, |v u i| ≤ 1)
    (D : ℝ) (hD : 1 ≤ D) (K : ℕ) (k : ℝ) (hk : 0 < k)
    (hcut : Real.log 2 + (K:ℝ)*Real.log (1 + (M:ℝ)*(2*n+3)) < k^2/(2*n))
    (F : Finset (Word n))
    (hmass : 2^n ≤ 2*(1+M*(2*n+3))^K * F.card)
    (hconst : ∀ x∈F, ∀ y∈F, ∀ u, label (v u) (hv u) D hD x = label (v u) (hv u) D hD y) :
    ∃ w : Word n, ∀ u, |proj (v u) w| ≤ D+Real.sqrt (2*k*Real.log (4*M)) := by
  classical
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let A : ℝ := 1+(M:ℝ)*(2*n+3)
  have hA : 0<A := by dsimp [A]; positivity
  have hf : F.Nonempty := by
    apply Finset.card_pos.mp; by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hmass
  have hfpos : (0:ℝ)<F.card := by exact_mod_cast Finset.card_pos.mpr hf
  have hscale : 2*A^K < Real.exp (k^2/(2*n)) := by
    have h := Real.exp_lt_exp.mpr hcut
    rwa [Real.exp_add,Real.exp_log (by norm_num),Real.exp_nat_mul,Real.exp_log hA] at h
  have hc : (2:ℝ)^n ≤ 2*A^K*F.card := by dsimp [A]; exact_mod_cast hmass
  have hsmall : (2:ℝ)^n < Real.exp (k^2/(2*n))*F.card :=
    hc.trans_lt (mul_lt_mul_of_pos_right hscale hfpos)
  let t : ℝ := k/n
  have ht : 0 ≤ t := div_nonneg hk.le hn'.le
  have hq : k^2/(2*(n:ℝ))+(n:ℝ)*t^2/2 = t*k := by dsimp [t]; field_simp; ring
  have hfbound : (2:ℝ)^n*Real.exp ((n:ℝ)*t^2/2) < F.card*Real.exp (t*k) := calc
    _ < (Real.exp (k^2/(2*n))*F.card)*Real.exp ((n:ℝ)*t^2/2) :=
      mul_lt_mul_of_pos_right hsmall (Real.exp_pos _)
    _ = _ := by rw [← hq,Real.exp_add]; ring
  obtain ⟨x,hx,y,hy,hxy⟩ := near_antipode F hf k t ht hfbound
  obtain ⟨z,hz⟩ := residual_completion hM v hv x y hk hxy.le
  refine ⟨fill x y z, discrepancy_of_same_bins v x y z (by linarith) ?_ hz⟩
  intro u
  exact (label_eq_iff _ _ _ _ _ _).mp (hconst x hx y hy u)
def sparsity (n M : ℕ) (D : ℝ) : ℕ := ⌈4*(M:ℝ)*Real.exp (-(D^2)/(2*n))⌉₊
def remainderSize (n M : ℕ) (K : ℕ) : ℝ :=
  Real.sqrt (2*n*(1+Real.log 2+(K:ℝ)*Real.log (1+(M:ℝ)*(2*n+3))))
def upperCap (n M : ℕ) (D : ℝ) : ℝ :=
  D+Real.sqrt (2*remainderSize n M (sparsity n M D) * Real.log (4*M))
theorem sparsity_ok (n M : ℕ) (D : ℝ) :
    4*(M:ℝ)*Real.exp (-(D^2)/(2*n)) ≤ (sparsity n M D:ℝ)+1 := by
  apply (Nat.le_ceil _).trans
  simp [sparsity]
theorem remainder_ok {n : ℕ} (hn : 0<n) (M K : ℕ) :
    0 < remainderSize n M K ∧
    Real.log 2+(K:ℝ)*Real.log (1+(M:ℝ)*(2*n+3)) < (remainderSize n M K)^2/(2*n) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h₂ : 0 ≤ Real.log (1+(M:ℝ)*(2*n+3)) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h₃ : 0 < 1+Real.log 2+(K:ℝ)*Real.log (1+(M:ℝ)*(2*n+3)) := by
    have := mul_nonneg (Nat.cast_nonneg K (α:=ℝ)) h₂
    linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have h₄ : 0 < 2*(n:ℝ)*(1+Real.log 2+(K:ℝ)*Real.log (1+(M:ℝ)*(2*n+3))) := by positivity
  unfold remainderSize
  refine ⟨Real.sqrt_pos.mpr h₄,?_⟩
  rw [Real.sq_sqrt h₄.le, lt_div_iff₀ (by positivity)]
  nlinarith
end
end QRAC.LogUpper
#print axioms QRAC.LogUpper.count_all_deviations
#print axioms QRAC.LogUpper.signing_from_family
#print axioms QRAC.LogUpper.remainder_ok
