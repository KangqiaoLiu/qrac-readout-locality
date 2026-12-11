import CubeTails
/-! The exponential moment of an odd Hamming-Lipschitz function via cube
induction, and the resulting near-antipodal pair in any large family. -/
namespace QRAC.LogUpper
open Finset
open scoped BigOperators
noncomputable section
def anti {n : ℕ} (x : Word n) : Word n := fun i => !(x i)
@[simp] theorem anti_anti {n : ℕ} (x : Word n) : anti (anti x) = x := by
  funext i; simp [anti]
@[simp] theorem anti_cons {n : ℕ} (b : Bool) (x : Word n) :
    anti (Fin.cons b x) = Fin.cons (!b) (anti x) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [anti]
@[simp] theorem ham_cons {n : ℕ} (b c : Bool) (x y : Word n) :
    hammingDist (Fin.cons b x : Word (n+1)) (Fin.cons c y) =
      (if b = c then 0 else 1) + hammingDist x y := by
  classical
  simp only [hammingDist,Finset.card_filter]
  rw [Fin.sum_univ_succ]
  by_cases h : b=c <;> simp [h,Fin.cons_succ,Fin.cons_zero]
@[simp] theorem ham_anti {n : ℕ} (x y : Word n) :
    hammingDist (anti x) (anti y) = hammingDist x y := by simp [hammingDist,anti]
theorem ham_anti_residual {n : ℕ} (x y : Word n) :
    hammingDist (anti x) y = (residual x y).card := by
  unfold hammingDist residual
  congr 1
  apply Finset.filter_congr
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp [anti,hx,hy]
private theorem sum_cube {n : ℕ} (g : Word (n+1) → ℝ) :
    ∑ z, g z = ∑ x : Word n, (g (Fin.cons true x)+g (Fin.cons false x)) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  rw [← e.sum_comp g, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rfl
private theorem exp_pair (a b t : ℝ) (hab : |a-b| ≤ 2) :
    Real.exp (t*a)+Real.exp (t*b) ≤
      (2*Real.exp (t^2/2))*Real.exp (t*((a+b)/2)) := by
  let z := t*(a-b)/2
  let m := t*((a+b)/2)
  have h₁ : t*a = m+z := by dsimp [m,z]; ring
  have h₂ : t*b = m+(-z) := by dsimp [m,z]; ring
  have hz : z^2 ≤ t^2 := by
    have hs : (a-b)^2 ≤ 2^2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hab
      |> (by simpa using ·)
    have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg t)
    dsimp [z]; nlinarith
  calc
    _ = (2*Real.cosh z)*Real.exp m := by
      rw [h₁,h₂,Real.exp_add,Real.exp_add,Real.cosh_eq]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr (by linarith))
theorem odd_mgf : ∀ {n : ℕ} (f : Word n → ℝ)
    (_hodd : ∀ x, f (anti x) = -f x)
    (_hlip : ∀ x y, |f x - f y| ≤ 2*(hammingDist x y:ℝ)) (t : ℝ),
    (∑ x, Real.exp (t*f x)) ≤ (2:ℝ)^n * Real.exp ((n:ℝ)*t^2/2) := by
  intro n
  induction n with
  | zero =>
    intro f hodd _ t
    let x : Word 0 := fun i => i.elim0
    have he : anti x=x := Subsingleton.elim _ _
    have hx := hodd x
    rw [he] at hx
    have hz : ∀ y, f y=0 := by
      intro y; rw [show y=x from Subsingleton.elim _ _]; linarith
    simp [hz,Word]
  | succ n ih =>
    intro f hodd hlip t
    let g : Word n → ℝ := fun x => (f (Fin.cons true x)+f (Fin.cons false x))/2
    have go (x : Word n) : g (anti x) = -g x := by
      have h₁ := hodd (Fin.cons true x)
      have h₂ := hodd (Fin.cons false x)
      simp only [anti_cons,Bool.not_true,Bool.not_false] at h₁ h₂
      dsimp [g]; linarith
    have gl (x y : Word n) : |g x-g y| ≤ 2*(hammingDist x y:ℝ) := by
      have h₁ := hlip (Fin.cons true x) (Fin.cons true y)
      have h₂ := hlip (Fin.cons false x) (Fin.cons false y)
      simp only [ham_cons,ite_true,zero_add] at h₁ h₂
      rw [abs_le] at h₁ h₂ ⊢
      dsimp [g]; constructor <;> linarith
    have pair (x : Word n) :
        Real.exp (t*f (Fin.cons true x))+Real.exp (t*f (Fin.cons false x)) ≤
        (2*Real.exp (t^2/2))*Real.exp (t*g x) := by
      apply exp_pair
      simpa using hlip (Fin.cons true x) (Fin.cons false x)
    rw [sum_cube]
    calc
      _ ≤ ∑ x, (2*Real.exp (t^2/2))*Real.exp (t*g x) := Finset.sum_le_sum fun x _ => pair x
      _ ≤ (2*Real.exp (t^2/2))*((2:ℝ)^n * Real.exp ((n:ℝ)*t^2/2)) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (ih g go gl t) (by positivity)
      _ = _ := by
        rw [pow_succ (2:ℝ) n,Nat.cast_succ,show ((n:ℝ)+1)*t^2/2 = t^2/2+n*t^2/2 by ring,
          Real.exp_add]; ring
def distF {n : ℕ} (F : Finset (Word n)) (hn : F.Nonempty) (x : Word n) : ℕ :=
  F.inf' hn (hammingDist x)
theorem distF_self {n : ℕ} {F : Finset (Word n)} (hn : F.Nonempty)
    {x : Word n} (hx : x∈F) : distF F hn x=0 := by
  have h := Finset.inf'_le (s := F) (hammingDist x) hx
  simpa [distF] using h
theorem distF_lip {n : ℕ} (F : Finset (Word n)) (hn : F.Nonempty) (x y : Word n) :
    |(distF F hn x:ℝ)-distF F hn y| ≤ (hammingDist x y:ℝ) := by
  have one (a b : Word n) : distF F hn a ≤ hammingDist a b + distF F hn b := by
    obtain ⟨z,hz,he⟩ := Finset.exists_mem_eq_inf' hn (hammingDist b)
    unfold distF; rw [he]
    exact (Finset.inf'_le (hammingDist a) hz).trans (hammingDist_triangle _ _ _)
  have h₁ : (distF F hn x:ℝ) ≤ hammingDist x y + (distF F hn y:ℝ) := by exact_mod_cast one x y
  have h₂ : (distF F hn y:ℝ) ≤ hammingDist x y + (distF F hn x:ℝ) := by
    rw [hammingDist_comm]; exact_mod_cast one y x
  rw [abs_le]; constructor <;> linarith
theorem near_antipode {n : ℕ} (F : Finset (Word n)) (hn : F.Nonempty)
    (k t : ℝ) (ht : 0≤t)
    (hmass : (2:ℝ)^n * Real.exp ((n:ℝ)*t^2/2) < F.card * Real.exp (t*k)) :
    ∃ x∈F, ∃ y∈F, ((residual x y).card:ℝ)<k := by
  classical
  let f (x : Word n) : ℝ := (distF F hn (anti x):ℝ)-distF F hn x
  have ho (x : Word n) : f (anti x) = -f x := by simp [f]
  have hl (x y : Word n) : |f x-f y| ≤ 2*(hammingDist x y:ℝ) := by
    have h₁ := distF_lip F hn x y
    have h₂ := distF_lip F hn (anti x) (anti y)
    rw [ham_anti] at h₂
    rw [abs_le] at h₁ h₂ ⊢
    dsimp [f]; constructor <;> linarith
  by_contra! h
  have hbig (x : Word n) (hx : x∈F) : k ≤ f x := by
    obtain ⟨y,hy,he⟩ := Finset.exists_mem_eq_inf' hn (hammingDist (anti x))
    change distF F hn (anti x) = _ at he
    simp only [f,distF_self hn hx,Nat.cast_zero,sub_zero,he,ham_anti_residual]
    exact h x hx y hy
  have hcontra : F.card*Real.exp (t*k) ≤ (2:ℝ)^n*Real.exp ((n:ℝ)*t^2/2) := calc
    _ = ∑ _x∈F, Real.exp (t*k) := by simp
    _ ≤ ∑ x∈F, Real.exp (t*f x) := Finset.sum_le_sum fun x hx =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hbig x hx) ht)
    _ ≤ ∑ x, Real.exp (t*f x) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
    _ ≤ _ := odd_mgf f ho hl t
  exact (not_le_of_gt hmass) hcontra
end
end QRAC.LogUpper
#print axioms QRAC.LogUpper.odd_mgf
#print axioms QRAC.LogUpper.near_antipode
