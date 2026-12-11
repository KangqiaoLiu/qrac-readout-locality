import UpperSigning
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
/-! Hoeffding estimates on the finite Boolean cube via the exact factored MGF. -/
namespace QRAC.LogUpper
open Finset
open scoped BigOperators
noncomputable section
theorem sum_mgf {n : ℕ} (v : Fin n → ℝ) (t : ℝ) :
    (∑ x : Word n, Real.exp (t * proj v x)) =
      (2:ℝ)^n * ∏ i, Real.cosh (t*v i) := by
  classical
  have hfactor := Finset.sum_prod_piFinset (ι := Fin n) (s := (univ : Finset Bool))
    (g := fun i b => Real.exp (t*(v i * sign b)))
  rw [Fintype.piFinset_univ] at hfactor
  calc
    _ = ∑ x : Word n, ∏ i, Real.exp (t * (v i * sign (x i))) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [proj, Finset.mul_sum, Real.exp_sum]
    _ = ∏ i, ∑ b : Bool, Real.exp (t*(v i*sign b)) := hfactor
    _ = ∏ i, 2 * Real.cosh (t*v i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Fintype.sum_bool, Real.cosh_eq]
      simp [sign]; ring
    _ = _ := by simp [Finset.prod_mul_distrib]
theorem sum_mgf_le {n : ℕ} (v : Fin n → ℝ) (t : ℝ) :
    (∑ x : Word n, Real.exp (t*proj v x)) ≤
      (2:ℝ)^n * Real.exp ((t^2/2) * ∑ i, (v i)^2) := by
  rw [sum_mgf]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    ∏ i, Real.cosh (t*v i) ≤ ∏ i, Real.exp ((t*v i)^2/2) :=
      Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
        (fun i _ => Real.cosh_le_exp_half_sq _)
    _ = _ := by
      rw [← Real.exp_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
theorem abs_mgf_le {n : ℕ} (v : Fin n → ℝ) (t : ℝ) :
    (∑ x : Word n, Real.exp (t*|proj v x|)) ≤
      2*(2:ℝ)^n * Real.exp ((t^2/2) * ∑ i, (v i)^2) := by
  have h (a : ℝ) : Real.exp (t*|a|) ≤ Real.exp (t*a)+Real.exp ((-t)*a) := by
    by_cases ha : 0 ≤ a
    · rw [abs_of_nonneg ha]; linarith [Real.exp_pos (-t*a)]
    · rw [abs_of_neg (lt_of_not_ge ha)]; rw [mul_neg, neg_mul]; linarith [Real.exp_pos (t*a)]
  calc
    _ ≤ ∑ x : Word n, (Real.exp (t*proj v x)+Real.exp ((-t)*proj v x)) :=
      Finset.sum_le_sum fun x _ => h _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      have h₁ := sum_mgf_le v t
      have h₂ := sum_mgf_le v (-t)
      rw [neg_sq] at h₂
      linarith
theorem tail_count {n : ℕ} (v : Fin n → ℝ) {t D : ℝ} (ht : 0 ≤ t) :
    (((univ : Finset (Word n)).filter (fun x => D ≤ |proj v x|)).card : ℝ) *
      Real.exp (t*D) ≤ 2*(2:ℝ)^n*Real.exp ((t^2/2)*∑ i, (v i)^2) := by
  classical
  let A := (univ : Finset (Word n)).filter (fun x => D ≤ |proj v x|)
  calc
    _ = ∑ _x ∈ A, Real.exp (t*D) := by simp [A]
    _ ≤ ∑ x ∈ A, Real.exp (t*|proj v x|) := by
      apply Finset.sum_le_sum; intro x hx
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).2 ht)
    _ ≤ ∑ x : Word n, Real.exp (t*|proj v x|) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
    _ ≤ _ := abs_mgf_le _ _
theorem exists_signing {n : ℕ} {U : Type*} [Fintype U]
    (v : U → Fin n → ℝ) {t B l : ℝ} (ht : 0 < t)
    (hv : ∀ u, ∑ i, (v u i)^2 ≤ l)
    (hcut : 2 * (Fintype.card U:ℝ) * Real.exp ((t^2/2)*l) < Real.exp (t*B)) :
    ∃ z : Word n, ∀ u, |proj (v u) z| ≤ B := by
  classical
  by_contra! h
  have hbad (x : Word n) : Real.exp (t*B) < ∑ u, Real.exp (t*|proj (v u) x|) := by
    obtain ⟨u, hu⟩ := h x
    apply (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hu ht)).trans_le
    exact Finset.single_le_sum (f := fun u => Real.exp (t*|proj (v u) x|))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ u)
  have hbad' := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Word n)))
    Finset.univ_nonempty (fun x _ => hbad x)
  have htotal : (∑ x : Word n, ∑ u, Real.exp (t*|proj (v u) x|)) ≤
      (Fintype.card U:ℝ)*(2*(2:ℝ)^n*Real.exp ((t^2/2)*l)) := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _u : U, 2*(2:ℝ)^n*Real.exp ((t^2/2)*l) := by
        apply Finset.sum_le_sum
        intro u _
        apply (abs_mgf_le (v u) t).trans
        gcongr
        exact hv _
      _ = _ := by simp
  have hc : Fintype.card (Word n) = 2^n := by simp [Word]
  simp [hc] at hbad'
  have hgood := mul_lt_mul_of_pos_left hcut (by positivity : (0:ℝ)<2^n)
  nlinarith only [hbad', htotal, hgood]
end
end QRAC.LogUpper
#print axioms QRAC.LogUpper.tail_count
#print axioms QRAC.LogUpper.exists_signing
