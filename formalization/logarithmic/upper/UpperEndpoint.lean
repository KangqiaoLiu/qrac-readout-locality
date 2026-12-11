import FiniteConverse
import SparseFiber
import PrivateRAC
/-! Unconditional finite converse for a private stochastic RAC. -/
namespace QRAC.LogUpper
open Finset QRAC.Logarithmic
noncomputable section
theorem finite_upper_signing {n M : ℕ} (hn : 0<n) (hM : 0<M)
    (v : Fin M → Fin n → ℝ) (hv : ∀ u i, |v u i| ≤ 1)
    (D : ℝ) (hD : 1 ≤ D) :
    ∃ w : Word n, ∀ u, |proj (v u) w| ≤ upperCap n M D := by
  classical
  let K := sparsity n M D
  let r (x : Word n) (u : Fin M) := label (v u) (hv u) D hD x
  have h := count_all_deviations hn v hv D hD K (sparsity_ok n M D)
  obtain ⟨p,hp⟩ := exists_large_sparse_fiber (central n) r K h
  let F := (univ : Finset (Word n)).filter fun x => r x=p
  have hs : 2^n ≤ 2*(1+M*(2*n+3))^K * F.card := by simpa [Word,F] using hp
  have hc (x) (hx:x∈F) (y) (hy:y∈F) (u) :
      label (v u) (hv u) D hD x = label (v u) (hv u) D hD y := by
    have hx' : r x=p := (Finset.mem_filter.mp hx).2
    have hy' : r y=p := (Finset.mem_filter.mp hy).2
    exact congrFun (hx'.trans hy'.symm) u
  obtain ⟨hk,hk'⟩ := remainder_ok hn M K
  exact signing_from_family hn hM v hv D hD K _ hk hk' F hs hc
theorem private_converse {n M : ℕ} (hn : 0<n) (hM : 0<M)
    (P : PrivateRAC n M) {s : ℝ} (h : Guarantees P s) (D : ℝ) (hD : 1 ≤ D) :
    (n:ℝ)*s ≤ upperCap n M D := by
  obtain ⟨w,hw⟩ := finite_upper_signing hn hM P.answer P.answer_abs D hD
  apply worstBias_le_of_uniform_row_cap P h w
  intro u
  calc
    SignedScore P w u = proj (P.answer u) w := by simp [SignedScore,proj,sign,inputSign,mul_comm]
    _ ≤ upperCap n M D := (le_abs_self _).trans (hw u)
end
end QRAC.LogUpper
#print axioms QRAC.LogUpper.finite_upper_signing
#print axioms QRAC.LogUpper.private_converse
