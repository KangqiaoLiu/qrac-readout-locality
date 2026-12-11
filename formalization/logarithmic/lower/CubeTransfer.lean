import WeightedTail
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
/-! A constant-probability joint event on the explicit finite sign cube. -/
noncomputable section
namespace QRAC.LogLower
set_option autoImplicit false

def sign (a : Bool) : ℝ := if a then 1 else -1

def centered (b : ℝ) : List ℝ → List Bool → ℝ
 | [], _ => 0
 | _::_, [] => 0
 | w::ws, x::xs => w*(sign x-b)+centered b ws xs

def signs : List Bool → ℝ
 | [] => 0
 | x::xs => sign x+signs xs

def cube (b : ℝ) : ℕ → (List Bool → ℝ) → ℝ
 | 0, f => f []
 | n+1, f => (1+b)/2*cube b n (fun x=>f (true::x)) +
             (1-b)/2*cube b n (fun x=>f (false::x))

theorem cube_congr (b : ℝ) (n : ℕ) (f g : List Bool → ℝ)
    (hg : ∀ x, x.length=n → f x=g x) : cube b n f = cube b n g := by
  induction n generalizing f g with
  | zero => simpa [cube] using hg [] rfl
  | succ n ih =>
    rw [cube,cube]
    rw [ih (fun x=>f (true::x)) (fun x=>g (true::x)) (fun x h=>hg _ (by simp [h]))]
    rw [ih (fun x=>f (false::x)) (fun x=>g (false::x)) (fun x h=>hg _ (by simp [h]))]

theorem cube_mono (b : ℝ) (n : ℕ) (hl : -1 ≤ b) (hr : b ≤ 1)
    (f g : List Bool → ℝ) (hg : ∀ x, x.length=n → f x ≤ g x) :
    cube b n f ≤ cube b n g := by
  induction n generalizing f g with
  | zero => exact hg [] rfl
  | succ n ih =>
    rw [cube,cube]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih _ _ (fun x h=>hg (true::x) (by simp [h]))) (by linarith))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun x h=>hg (false::x) (by simp [h]))) (by linarith))

theorem cube_add (b : ℝ) (n : ℕ) (f g : List Bool → ℝ) :
    cube b n (fun x=> f x+g x) = cube b n f + cube b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [cube]
    rw [ih (fun x=>f (true::x)) (fun x=>g (true::x)), ih (fun x=>f (false::x)) (fun x=>g (false::x))]; ring

theorem cube_scale (b : ℝ) (n : ℕ) (k : ℝ) (f : List Bool → ℝ) :
    cube b n (fun x=> k*f x) = k*cube b n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [cube]
    rw [ih (fun x=>f (true::x)), ih (fun x=>f (false::x))]; ring

theorem cube_center (b : ℝ) (ws : List ℝ) (s : ℝ) (f : ℝ → ℝ) :
    cube b ws.length (fun x=> f (s+centered b ws x)) = eval b ws s f := by
  induction ws generalizing s with
  | nil => simp [cube, eval, centered]
  | cons w ws ih =>
    simp only [List.length_cons, cube, eval, centered, sign, ↓reduceIte, Bool.false_eq_true, ← add_assoc, ih]

theorem cube_center_zero (b : ℝ) (ws : List ℝ) (f : ℝ → ℝ) :
    cube b ws.length (fun x=> f (centered b ws x)) = eval b ws 0 f := by
  simpa using cube_center b ws 0 f

theorem centered_ones (b : ℝ) (x : List Bool) :
    centered b (List.replicate x.length 1) x = signs x - (x.length:ℝ)*b := by
  induction x with
  | nil => simp [centered, signs]
  | cons a x ih => simp only [List.length_cons, List.replicate_succ, centered, one_mul, signs, ih, Nat.cast_add, Nat.cast_one]; ring

theorem ps_replicate (k n : ℕ) : ps k (List.replicate n 1) = (n:ℝ) := by
  induction n with
  | zero => simp [ps]
  | succ n ih => simp [List.replicate_succ, ps, ih, Nat.cast_succ]; ring

theorem sum_sign_variance (b : ℝ) (n : ℕ) :
    cube b n (fun x=> (signs x-(n:ℝ)*b)^2) = n*(1-b^2) := by
  have h := cube_center_zero b (List.replicate n 1) (fun y=>y^2)
  simp only [List.length_replicate] at h
  calc
    _ = cube b n (fun x=> (centered b (List.replicate n 1) x)^2) := by
      apply cube_congr; intro x hx; rw [←hx, centered_ones]
    _ = _ := by rw [h, moment_two, ps_replicate]; ring

def aCut (n : ℕ) : ℝ := Real.sqrt (24*(n:ℝ))

def good (b : ℝ) (ws : List ℝ) (x : List Bool) : ℝ :=
  if 0 ≤ centered b ws x ∧ signs x - (ws.length:ℝ)*b ≤ aCut ws.length then 1 else 0

theorem cheb_step (v z a : ℝ) (ha : 0 ≤ a) :
    a^2*hit v ≤ a^2*(if 0≤v ∧ z≤a then (1:ℝ) else 0)+z^2 := by
  by_cases hv : 0 ≤ v
  · by_cases hz : z ≤ a
    · simp [hit,hv,hz, sq_nonneg]
    · simp [hit,hv,hz]; nlinarith [sq_nonneg (z-a),mul_nonneg ha (show 0 ≤ z-a by linarith)]
  · simp [hit,hv, sq_nonneg]

theorem typical_tilted (b : ℝ) (ws : List ℝ) (hb : |b|≤1/2) (hw : ws.sum ≠ 0) :
    (1:ℝ)/24 ≤ cube b ws.length (good b ws) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hb
  let n := ws.length
  have hn : 0 < (n:ℝ) := by
    cases ws with
    | nil => simp at hw
    | cons a ws => dsimp [n]; positivity
  let a := aCut n
  have ha : 0≤a := Real.sqrt_nonneg _
  have haa : a^2=24*(n:ℝ) := Real.sq_sqrt (by positivity)
  let t := fun x=> hit (centered b ws x)
  let z := fun x=> (signs x-(n:ℝ)*b)^2
  have main := cube_mono b n (by linarith) (by linarith)
    (fun x => a^2*t x) (fun x=> a^2*good b ws x + z x)
    (fun x _ => cheb_step (centered b ws x) (signs x-(n:ℝ)*b) a ha)
  rw [cube_scale, cube_add, cube_scale, haa] at main
  have hm : cube b n z = (n:ℝ)*(1-b^2) := sum_sign_variance b n
  rw [hm] at main
  have hp : (1:ℝ)/12 ≤ cube b n t := by
    change _ ≤ cube b ws.length (fun x=>hit (centered b ws x))
    rw [cube_center_zero]; exact tilted_one_twelfth b ws hb hw
  by_contra! hf
  have h₁ := mul_lt_mul_of_pos_left hf hn
  have h₂ := mul_le_mul_of_nonneg_left hp hn.le
  nlinarith only [main,h₁,h₂,mul_nonneg hn.le (sq_nonneg b)]

#print axioms typical_tilted
end QRAC.LogLower
