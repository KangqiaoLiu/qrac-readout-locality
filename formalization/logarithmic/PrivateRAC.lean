import Mathlib.Tactic

/-! A private RAC has real decoder mean signs and one encoder distribution
over stored messages per input. -/
open scoped BigOperators
namespace QRAC.Logarithmic

def inputSign (x : Bool) : ℝ := if x then 1 else -1

structure PrivateRAC (n M : ℕ) where
  answer : Fin M → Fin n → ℝ
  answer_abs : ∀ u i, |answer u i| ≤ 1
  weight : (Fin n → Bool) → Fin M → ℝ
  weight_nonneg : ∀ x u, 0 ≤ weight x u
  weight_sum : ∀ x, ∑ u, weight x u = 1

def Guarantees {n M : ℕ} (P : PrivateRAC n M) (s : ℝ) : Prop :=
  ∀ x i, s ≤ inputSign (x i) * (∑ u, P.weight x u * P.answer u i)

def SignedScore {n M : ℕ} (P : PrivateRAC n M)
    (x : Fin n → Bool) (u : Fin M) : ℝ :=
  ∑ i, inputSign (x i) * P.answer u i

theorem meanScore_ge {n M : ℕ} (P : PrivateRAC n M) {s : ℝ}
    (h : Guarantees P s) (x : Fin n → Bool) :
    (n : ℝ) * s ≤ ∑ u, P.weight x u * SignedScore P x u := by
  calc
    (n : ℝ) * s = ∑ _i : Fin n, s := by simp
    _ ≤ ∑ i, inputSign (x i) * (∑ u, P.weight x u * P.answer u i) :=
      Finset.sum_le_sum fun i _ => h x i
    _ = ∑ u, P.weight x u * SignedScore P x u := by
      simp only [SignedScore, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      ext u
      exact Finset.sum_congr rfl (fun i _ => by ring)

theorem worstBias_le_of_uniform_row_cap {n M : ℕ} (P : PrivateRAC n M) {s B : ℝ}
    (h : Guarantees P s) (x : Fin n → Bool) (hcap : ∀ u, SignedScore P x u ≤ B) :
    (n : ℝ) * s ≤ B := by
  refine (meanScore_ge P h x).trans ?_
  calc
    _ ≤ ∑ u, P.weight x u * B :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hcap u) (P.weight_nonneg x u)
    _ = B := by rw [← Finset.sum_mul, P.weight_sum, one_mul]

theorem support_of_guarantees {n M : ℕ} (P : PrivateRAC n M) {s : ℝ}
    (h : Guarantees P s) (a : Fin n → ℝ) :
    ∃ u : Fin M, s * (∑ i, |a i|) ≤ ∑ i, a i * P.answer u i := by
  let x : Fin n → Bool := fun i => decide (0 ≤ a i)
  have hs (i : Fin n) : |a i| * inputSign (x i) = a i := by
    by_cases ha : 0 ≤ a i
    · simp [x, inputSign, ha, abs_of_nonneg ha]
    · simp [x, inputSign, ha, abs_of_neg (lt_of_not_ge ha)]
  have hmean : s * (∑ i, |a i|) ≤ ∑ u, P.weight x u * (∑ i, a i * P.answer u i) := by
    rw [Finset.mul_sum]
    calc
      ∑ i, s * |a i| ≤ ∑ i, a i * (∑ u, P.weight x u * P.answer u i) := by
        apply Finset.sum_le_sum
        intro i _
        let v := ∑ u, P.weight x u * P.answer u i
        change s * |a i| ≤ a i * v
        have hi : s * |a i| ≤ (inputSign (x i) * v) * |a i| :=
          mul_le_mul_of_nonneg_right (h x i) (abs_nonneg (a i))
        calc
          s * |a i| ≤ (inputSign (x i) * v) * |a i| := hi
          _ = (|a i| * inputSign (x i)) * v := by ring
          _ = a i * v := by rw [hs i]
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        ext u
        exact Finset.sum_congr rfl (fun i _ => by ring)
  by_contra! hn
  let T := s * (∑ i, |a i|)
  have hex : ∃ u, 0 < P.weight x u := by
    by_contra! hz
    have hsum : ∑ u, P.weight x u ≤ 0 := by
      simpa using (Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => hz u))
    rw [P.weight_sum] at hsum
    norm_num at hsum
  obtain ⟨u,hpos⟩ := hex
  have hlt : (∑ v, P.weight x v * (∑ i, a i * P.answer v i)) <
      ∑ v, P.weight x v * T := by
    apply Finset.sum_lt_sum
    · exact fun v _ => mul_le_mul_of_nonneg_left (hn v).le (P.weight_nonneg x v)
    · exact ⟨u, Finset.mem_univ u, mul_lt_mul_of_pos_left (hn u) hpos⟩
  rw [← Finset.sum_mul, P.weight_sum, one_mul] at hlt
  exact (not_lt_of_ge hmean) hlt
#print axioms support_of_guarantees
#print axioms meanScore_ge
#print axioms worstBias_le_of_uniform_row_cap
end QRAC.Logarithmic
