import CubeTransfer
/-! Explicit moderate-deviation likelihood bound for the uniform sign cube. -/
noncomputable section
namespace QRAC.LogLower
set_option autoImplicit false

def density (b : ℝ) : List Bool → ℝ
 | [] => 1
 | v::vs => (1+b*sign v)*density b vs

theorem change_law (b : ℝ) (n : ℕ) (f : List Bool→ℝ) :
    cube b n f = cube 0 n (fun x=>density b x*f x) := by
  induction n generalizing f with
  | zero => simp [cube,density]
  | succ n ih =>
    simp only [cube,density,sign, ↓reduceIte, Bool.false_eq_true,
      mul_one, mul_neg_one, add_zero, sub_zero, mul_assoc]
    rw [ih (fun x=>f (true::x)),ih (fun x=>f (false::x))]
    rw [cube_scale, cube_scale]
    ring

theorem log_quadratic (t : ℝ) (ht : |t|≤1/2) :
    Real.log (1+t) ≤ t-t^2/2+2*|t|^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith : |-t| < 1) 2
  simp only [abs_neg] at h
  have h' := (le_abs_self _).trans h
  norm_num [Finset.sum_range_succ] at h'
  have hd : 0<1-|t| := by linarith
  have hh : |t|^3/(1-|t|) ≤ 2*|t|^3 := (div_le_iff₀ hd).mpr (by nlinarith only [mul_nonneg (show 0≤|t|^3 by positivity) (show 0≤1-2*|t| by linarith)])
  linarith

theorem sign_factor (b : ℝ) (hb : 0≤b) (hu : b≤1/2) (v : Bool) :
    1+b*sign v ≤ Real.exp (b*sign v-b^2/2+2*b^3) := by
  have ht : |b*sign v|≤1/2 := by cases v <;> simpa [sign,abs_of_nonneg hb] using hu
  have hh := log_quadratic (b*sign v) ht
  have pos : 0 < 1+b*sign v := by
    cases v <;> simp [sign] <;> linarith
  apply (Real.log_le_iff_le_exp pos).mp
  cases v <;> simpa [sign,abs_of_nonneg hb] using hh

theorem density_nonneg (b : ℝ) (hb : |b|≤1) (x : List Bool) : 0≤density b x := by
  obtain ⟨hl,hr⟩ := abs_le.mp hb
  induction x with
  | nil => simp [density]
  | cons a x ih =>
    apply mul_nonneg _ ih
    cases a <;> simp [sign] <;> linarith

def logMajorant (b : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)*b^2/2+b*aCut n+2*(n:ℝ)*b^3

theorem density_estimate (b : ℝ) (hb : 0≤b) (hu : b≤1/2) (x : List Bool) :
    density b x ≤ Real.exp (b*signs x-(x.length:ℝ)*b^2/2+2*(x.length:ℝ)*b^3) := by
  induction x with
  | nil => simp [density,signs]
  | cons a x ih =>
    calc
      _ ≤ Real.exp (b*sign a-b^2/2+2*b^3) *
          Real.exp (b*signs x-(x.length:ℝ)*b^2/2+2*(x.length:ℝ)*b^3) :=
        mul_le_mul (sign_factor b hb hu a) ih
          (density_nonneg b (by rw [abs_of_nonneg hb]; linarith) _) (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add]; congr 1; simp only [signs,List.length_cons,Nat.cast_add,Nat.cast_one]; ring

theorem density_good (b : ℝ) (hb : 0≤b) (hu : b≤1/2) (ws : List ℝ) (x : List Bool)
    (hx : x.length=ws.length) :
    density b x*good b ws x ≤
      Real.exp (logMajorant b ws.length)*hit (centered b ws x) := by
  by_cases h : 0≤centered b ws x ∧ signs x-(ws.length:ℝ)*b ≤ aCut ws.length
  · simp [good,hit,h]
    apply (density_estimate b hb hu x).trans
    apply Real.exp_le_exp.mpr
    rw [hx]; dsimp [logMajorant]
    nlinarith only [mul_le_mul_of_nonneg_left h.2 hb]
  · simp only [good, ite_eq_right h, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (by unfold hit; split <;> norm_num)

theorem centered_shift (b : ℝ) (ws : List ℝ) (x : List Bool) (hx : x.length=ws.length) :
    centered b ws x = centered 0 ws x - b*ws.sum := by
  induction ws generalizing x with
  | nil => simp [centered]
  | cons w ws ih =>
    cases x with
    | nil => simp at hx
    | cons a x =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at hx
      simp only [centered,sub_zero,List.sum_cons,ih x hx]; ring

theorem uniform_abs (ws : List ℝ) (s : ℝ) (f : ℝ→ℝ) :
    eval 0 ws s f = eval 0 (ws.map abs) s f := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    by_cases hw : 0≤w
    · simp [eval,abs_of_nonneg hw,ih]
    · have hn := abs_of_neg (lt_of_not_ge hw)
      simp [eval,hn,ih]; ring

theorem uniform_projection_tail (b : ℝ) (hb : 0≤b) (hu : b≤1/2)
    (ws : List ℝ) (hnorm : (ws.map abs).sum = 1) :
    Real.exp (-(logMajorant b ws.length))/24 ≤
      cube 0 ws.length (fun x=>hit (centered 0 ws x - b)) := by
  let u := ws.map abs
  have hlen : u.length=ws.length := by simp [u]
  have hu₁ : u.sum=1 := hnorm
  have ht := typical_tilted b u (by simpa [abs_of_nonneg hb] using hu) (by rw [hu₁]; norm_num)
  rw [change_law] at ht
  have comp := cube_mono 0 u.length (by norm_num) (by norm_num)
    (fun x=>density b x*good b u x)
    (fun x=>Real.exp (logMajorant b u.length)*hit (centered b u x))
    (fun x h=>density_good b hb hu u x h)
  rw [cube_scale] at comp
  have h' := ht.trans comp
  have hxfer : cube 0 u.length (fun x=>hit (centered b u x)) =
      cube 0 ws.length (fun x=>hit (centered 0 ws x-b)) := by
    calc
      _ = cube 0 u.length (fun x=>hit (centered 0 u x-b)) := by
        apply cube_congr; intro x hx; rw [centered_shift b u x hx,hu₁,mul_one]
      _ = eval 0 u 0 (fun y=>hit (y-b)) := cube_center_zero 0 u (fun y=>hit (y-b))
      _ = eval 0 ws 0 (fun y=>hit (y-b)) := (uniform_abs ws 0 _).symm
      _ = _ := (cube_center_zero 0 ws (fun y=>hit (y-b))).symm
  rw [hxfer, hlen] at h'
  rw [Real.exp_neg]; apply (le_of_mul_le_mul_left _ (Real.exp_pos (logMajorant b ws.length)))
  calc
    _ = (1:ℝ)/24 := by field_simp
    _ ≤ _ := h'

#print axioms change_law
#print axioms uniform_projection_tail
end QRAC.LogLower
