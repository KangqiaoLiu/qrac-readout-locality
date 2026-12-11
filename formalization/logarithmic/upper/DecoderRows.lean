import Antipodes
/-! Concrete bounded integer bin labels and Gaussian completion of the residual. -/
namespace QRAC.LogUpper
open Finset
open scoped BigOperators
noncomputable section
theorem proj_abs_le {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1) (x : Word n) :
    |proj v x| ≤ n := by
  unfold proj
  calc
    _ ≤ ∑ i, |v i*sign (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      have hsign : |sign (x i)|=1 := by cases h : x i <;> norm_num [sign]
      simpa [hsign] using hv i
    _ = _ := by simp
theorem sq_sum_le {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    (∑ i, (v i)^2) ≤ (n:ℝ) := by
  calc
    _ ≤ ∑ _i : Fin n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have h := abs_le.mp (hv i)
      nlinarith [mul_nonneg (by linarith [h.1] : 0 ≤ 1+v i) (by linarith [h.2] : 0 ≤ 1-v i)]
    _ = _ := by simp
theorem bin_range {n : ℕ} {D a : ℝ} (hD : 1 ≤ D) (ha : |a| ≤ n) :
    -(n:ℤ)-1 ≤ bin D a ∧ bin D a ≤ (n:ℤ)+1 := by
  have hpos : 0 < 2*D := by linarith
  have h' : |a/(2*D)| ≤ n := by
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    exact ha.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  obtain ⟨hl,hu⟩ := abs_le.mp h'
  have h₁ := Int.floor_le (a/(2*D)+1/2)
  have h₂ := Int.lt_floor_add_one (a/(2*D)+1/2)
  constructor
  · have hh : -(n:ℝ)-1 ≤ (bin D a:ℝ) := by unfold bin; linarith
    exact_mod_cast hh
  · have hh : (bin D a:ℝ) ≤ (n:ℝ)+1 := by unfold bin; linarith
    exact_mod_cast hh
def label {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1)
    (D : ℝ) (hD : 1 ≤ D) (x : Word n) : Fin (2*n+3) :=
  let z := bin D (proj v x)
  have hz := bin_range hD (proj_abs_le v hv x)
  ⟨(z+(n:ℤ)+1).toNat,by dsimp [z]; omega⟩
def central (n : ℕ) : Fin (2*n+3) := ⟨n+1,by omega⟩
theorem label_eq_iff {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1)
    (D : ℝ) (hD : 1 ≤ D) (x y : Word n) :
    label v hv D hD x = label v hv D hD y ↔ bin D (proj v x) = bin D (proj v y) := by
  rw [Fin.ext_iff]
  simp only [label]
  have h₁ := bin_range hD (proj_abs_le v hv x)
  have h₂ := bin_range hD (proj_abs_le v hv y)
  omega
theorem label_ne_implies_tail {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1)
    (D : ℝ) (hD : 1 ≤ D) (x : Word n) (hx : label v hv D hD x ≠ central n) :
    D ≤ |proj v x| := by
  by_contra! h
  have hp : 0 < 2*D := by linarith
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have h₁ : -(1/2:ℝ) < proj v x/(2*D) := (lt_div_iff₀ hp).mpr (by linarith)
  have h₂ : proj v x/(2*D) < (1/2:ℝ) := (div_lt_iff₀ hp).mpr (by linarith)
  have h0 : bin D (proj v x) = 0 := by
    apply Int.floor_eq_zero_iff.mpr
    constructor <;> linarith
  apply hx; apply Fin.ext; simp [label,central,h0]
theorem noncentral_count {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1)
    (D : ℝ) (hD : 1 ≤ D) :
    (((univ : Finset (Word n)).filter (fun x => label v hv D hD x ≠ central n)).card : ℝ) ≤
      2*(2:ℝ)^n*Real.exp (-(D^2)/(2*n)) := by
  classical
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let t : ℝ := D/n
  have ht : 0 ≤ t := div_nonneg (by linarith) hn'.le
  have hsub := Finset.card_le_card (show
    (univ : Finset (Word n)).filter (fun x => label v hv D hD x ≠ central n) ⊆
    univ.filter (fun x => D ≤ |proj v x|) from fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, label_ne_implies_tail _ _ _ _ _ (Finset.mem_filter.mp hx).2⟩)
  have htai := tail_count v (D := D) ht
  have huv : (t^2 / 2) * ∑ i, (v i)^2 ≤ (t^2 / 2) * n :=
    mul_le_mul_of_nonneg_left (sq_sum_le _ hv) (by positivity)
  have hcalc : -D^2/(2*(n:ℝ))+t*D = (t^2/2)*n := by dsimp [t]; field_simp; ring
  apply (Nat.cast_le.mpr hsub : (_:ℝ) ≤ _).trans
  apply le_of_mul_le_mul_right (a := Real.exp (t*D)) ?_ (Real.exp_pos _)
  rw [mul_assoc, ← Real.exp_add, hcalc]
  exact htai.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huv) (by positivity))
theorem residual_completion {n M : ℕ} (hM : 0 < M) (v : Fin M → Fin n → ℝ)
    (hv : ∀ u i, |v u i| ≤ 1) (x y : Word n) {k : ℝ} (hk : 0 < k)
    (hl : ((residual x y).card:ℝ) ≤ k) :
    ∃ z : Word n, ∀ u, |∑ i ∈ residual x y, v u i*sign (z i)| ≤
      Real.sqrt (2*k*Real.log (4*M)) := by
  classical
  let S := residual x y
  let w (u : Fin M) (i : Fin n) : ℝ := if i ∈ S then v u i else 0
  have hw (u : Fin M) : (∑ i, (w u i)^2) ≤ k := by
    calc
      _ ≤ ∑ i : Fin n, (if i ∈ S then (1:ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ S
        · simpa [w,hi] using hv u i
        · simp [w,hi]
      _ = (S.card:ℝ) := by simp
      _ ≤ _ := hl
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hlog : 0 < Real.log (4*(M:ℝ)) := Real.log_pos (by linarith)
  let B := Real.sqrt (2*k*Real.log (4*M))
  let t := B/k
  have hB : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have ht : 0 < t := div_pos hB hk
  have hs : B^2 = 2*k*Real.log (4*M) := Real.sq_sqrt (by positivity)
  have ht₁ : (t^2/2)*k = Real.log (4*M) := by dsimp [t]; field_simp; linarith
  have ht₂ : t*B = Real.log (4*M)+Real.log (4*M) := by dsimp [t]; field_simp; nlinarith
  have hcut : 2*(Fintype.card (Fin M):ℝ)*Real.exp ((t^2/2)*k) < Real.exp (t*B) := by
    rw [ht₁,ht₂,Real.exp_add,Real.exp_log (by positivity)]
    simp; nlinarith
  obtain ⟨z,hz⟩ := exists_signing w ht hw hcut
  refine ⟨z, fun u => ?_⟩
  have he : proj (w u) z = ∑ i ∈ S, v u i*sign (z i) := by
    unfold proj S residual; rw [Finset.sum_filter]; apply Finset.sum_congr rfl
    intro i _; by_cases h : x i = y i <;> simp [w,S,residual,h]
  simpa only [he] using hz u
end
end QRAC.LogUpper
#print axioms QRAC.LogUpper.noncentral_count
#print axioms QRAC.LogUpper.residual_completion
