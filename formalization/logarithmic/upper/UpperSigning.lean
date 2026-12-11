import Mathlib.Tactic
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Order.Floor.Ring

/-! Finite signing geometry. The decoder rows are real conditional answer means. -/
namespace QRAC.LogUpper
open Finset
open scoped BigOperators
noncomputable section
abbrev Word (n : ℕ) := Fin n → Bool
def sign (b : Bool) : ℝ := if b then 1 else -1
def proj {n : ℕ} (v : Fin n → ℝ) (x : Word n) : ℝ := ∑ i, v i * sign (x i)
def fill {n : ℕ} (x y z : Word n) : Word n := fun i => if x i = y i then z i else x i
def residual {n : ℕ} (x y : Word n) : Finset (Fin n) := univ.filter (fun i => x i=y i)
theorem residual_card {n : ℕ} (x y : Word n) :
    (residual x y).card + hammingDist x y = n := by
  classical
  simp only [residual,hammingDist]
  rw [Finset.card_filter_add_card_filter_not]
  simp
theorem proj_fill {n : ℕ} (v : Fin n → ℝ) (x y z : Word n) :
    proj v (fill x y z) =
    (proj v x - proj v y)/2 + ∑ i ∈ residual x y, v i * sign (z i) := by
  classical
  unfold residual proj
  rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> cases h' : y i <;> simp [fill, h, h', sign] <;> ring
def bin (D t : ℝ) : ℤ := ⌊t / (2*D) + 1/2⌋
theorem same_bin_bound {a b D : ℝ} (hD : 0 < D) (h : bin D a = bin D b) :
    |a-b| ≤ 2*D := by
  have h2 : 0 < 2*D := by positivity
  have h₁ := Int.floor_le (a/(2*D)+1/2)
  have h₂ := Int.lt_floor_add_one (a/(2*D)+1/2)
  have h₃ := Int.floor_le (b/(2*D)+1/2)
  have h₄ := Int.lt_floor_add_one (b/(2*D)+1/2)
  unfold bin at h
  rw [h] at h₁ h₂
  have ha : a / (2*D) - b / (2*D) ≤ 1 := by linarith
  have hb : -(1:ℝ) ≤ a / (2*D) - b / (2*D) := by linarith
  rw [← sub_div] at ha hb
  rw [div_le_iff₀ h2] at ha
  rw [le_div_iff₀ h2] at hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem discrepancy_of_same_bins {n : ℕ} {U : Type*} (v : U → Fin n → ℝ)
    (x y z : Word n) {D B : ℝ} (hD : 0 < D)
    (hf : ∀ u, bin D (proj (v u) x) = bin D (proj (v u) y))
    (hr : ∀ u, |∑ i ∈ residual x y, v u i * sign (z i)| ≤ B) :
    ∀ u, |proj (v u) (fill x y z)| ≤ D+B := by
  intro u
  rw [proj_fill]
  apply (abs_add_le ..).trans
  apply add_le_add _ (hr u)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith [same_bin_bound hD (hf u)])
theorem private_bias_bound {n : ℕ} {U : Type*} [Fintype U]
    (v : U → Fin n → ℝ) (p : Word n → U → ℝ) (s : ℝ)
    (hp : ∀ x u, 0 ≤ p x u) (hm : ∀ x, ∑ u, p x u = 1)
    (hs : ∀ x i, s ≤ ∑ u, p x u * (v u i * sign (x i)))
    (z : Word n) {C : ℝ} (hz : ∀ u, |proj (v u) z| ≤ C) :
    (n:ℝ)*s ≤ C := by
  classical
  calc
    (n:ℝ)*s = ∑ _i : Fin n, s := by simp
    _ ≤ ∑ i, ∑ u, p z u * (v u i * sign (z i)) := Finset.sum_le_sum fun i _ => hs z i
    _ = ∑ u, p z u * proj (v u) z := by rw [Finset.sum_comm]; simp [proj, Finset.mul_sum]
    _ ≤ ∑ u, p z u * C := Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hz u)) (hp z u)
    _ = C := by rw [← Finset.sum_mul, hm, one_mul]
end
end QRAC.LogUpper
#print axioms QRAC.LogUpper.residual_card
#print axioms QRAC.LogUpper.proj_fill
#print axioms QRAC.LogUpper.discrepancy_of_same_bins
#print axioms QRAC.LogUpper.private_bias_bound
