import PrivateRAC
import Mathlib.Order.ConditionallyCompleteLattice.Basic

open scoped BigOperators
namespace QRAC.Logarithmic

def achievable (n m : ℕ) : Set ℝ := {s | ∃ P : PrivateRAC n (2^m), Guarantees P s}
def achievableDet (n m : ℕ) : Set ℝ :=
  {s | ∃ P : PrivateRAC n (2^m),
    (∀ u i, P.answer u i = -1 ∨ P.answer u i = 1) ∧ Guarantees P s}

noncomputable def opt (n m : ℕ) : ℝ := sSup (achievable n m)
noncomputable def optDet (n m : ℕ) : ℝ := sSup (achievableDet n m)

theorem achievableDet_subset (n m : ℕ) : achievableDet n m ⊆ achievable n m := by
  rintro s ⟨P, _, h⟩
  exact ⟨P, h⟩

theorem achievable_bddAbove {n m : ℕ} (hn : 0 < n) : BddAbove (achievable n m) := by
  refine ⟨1, ?_⟩
  rintro s ⟨P, h⟩
  let x : Fin n → Bool := fun _ => true
  have hw := h x ⟨0, hn⟩
  simp only [x, inputSign, ite_true, one_mul] at hw
  refine hw.trans ?_
  calc
    _ ≤ ∑ u, P.weight x u * 1 := Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left ((abs_le.mp (P.answer_abs u _)).2) (P.weight_nonneg _ _)
    _ = 1 := by simpa only [mul_one] using P.weight_sum x

theorem neg_one_achievableDet (n m : ℕ) : -1 ∈ achievableDet n m := by
  let P : PrivateRAC n (2^m) :=
    { answer := fun _ _ => 1
      answer_abs := by intros; norm_num
      weight := fun _ _ => ((2 : ℝ)^m)⁻¹
      weight_nonneg := by intros; positivity
      weight_sum := by
        intro x
        simp [show (2 : ℝ) ^ m ≠ 0 by positivity] }
  refine ⟨P, fun _ _ => Or.inr rfl, ?_⟩
  intro x i
  change -1 ≤ inputSign (x i) * (∑ u, P.weight x u * 1)
  simp only [mul_one, P.weight_sum]
  cases x i <;> simp [inputSign]

theorem optDet_le_opt {n m : ℕ} (hn : 0 < n) : optDet n m ≤ opt n m :=
  csSup_le_csSup (achievable_bddAbove hn) ⟨_, neg_one_achievableDet n m⟩ (achievableDet_subset n m)

theorem le_opt_of_guarantees {n m : ℕ} (hn : 0 < n) {s : ℝ}
    (P : PrivateRAC n (2^m)) (hs : Guarantees P s) : s ≤ opt n m :=
  le_csSup (achievable_bddAbove hn) ⟨P, hs⟩

theorem opt_le_of_all_guarantees {n m : ℕ} {c : ℝ}
    (h : ∀ (P : PrivateRAC n (2^m)) (s : ℝ), Guarantees P s → s ≤ c) : opt n m ≤ c := by
  apply csSup_le ⟨_, achievableDet_subset n m (neg_one_achievableDet n m)⟩
  rintro s ⟨P, hs⟩
  exact h P s hs

theorem zero_achievable (n m : ℕ) : 0 ∈ achievable n m := by
  let P : PrivateRAC n (2^m) :=
    { answer := fun _ _ => 0
      answer_abs := by intros; norm_num
      weight := fun _ _ => ((2 : ℝ)^m)⁻¹
      weight_nonneg := by intros; positivity
      weight_sum := by
        intro x
        simp [show (2 : ℝ) ^ m ≠ 0 by positivity] }
  refine ⟨P, ?_⟩
  intro x i
  change 0 ≤ inputSign (x i) * (∑ u, P.weight x u * 0)
  simp

theorem opt_nonnegative {n m : ℕ} (hn : 0 < n) : 0 ≤ opt n m :=
  le_csSup (achievable_bddAbove hn) (zero_achievable n m)

theorem lt_opt_iff_exists_strict_guarantee {n m : ℕ} (hn : 0 < n) {c : ℝ} :
    c < opt n m ↔ ∃ (P : PrivateRAC n (2^m)) (s : ℝ), c < s ∧ Guarantees P s := by
  constructor
  · intro hc
    by_contra! h
    exact (not_lt_of_ge (opt_le_of_all_guarantees fun P s hs => not_lt.mp (fun ht => h P s ht hs))) hc
  · rintro ⟨P, s, hs, hP⟩
    exact hs.trans_le (le_opt_of_guarantees hn P hP)

#print axioms lt_opt_iff_exists_strict_guarantee
#print axioms opt_nonnegative
#print axioms optDet_le_opt
#print axioms le_opt_of_guarantees
#print axioms opt_le_of_all_guarantees

end QRAC.Logarithmic
