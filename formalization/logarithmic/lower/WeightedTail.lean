import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Uniform half-space bound for independent tilted signs via exact moments. -/
noncomputable section
namespace QRAC.LogLower
set_option autoImplicit false

def eval (b : ℝ) : List ℝ → ℝ → (ℝ → ℝ) → ℝ
  | [], s, f => f s
  | w :: ws, s, f =>
    ((1+b)/2) * eval b ws (s+w*(1-b)) f +
    ((1-b)/2) * eval b ws (s+w*(-1-b)) f

def ps (k : ℕ) : List ℝ → ℝ
  | [] => 0
  | w::ws => w^k + ps k ws

theorem moment_one (b : ℝ) (ws : List ℝ) (s : ℝ) :
    eval b ws s (fun x => x) = s := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih => simp only [eval, ih]; ring

theorem moment_two (b : ℝ) (ws : List ℝ) (s : ℝ) :
    eval b ws s (fun x => x^2) = s^2 + (1-b^2)*ps 2 ws := by
  induction ws generalizing s with
  | nil => simp [eval, ps]
  | cons w ws ih => simp only [eval, ps, ih]; ring

theorem moment_four (b : ℝ) (ws : List ℝ) (s : ℝ) :
    eval b ws s (fun x => x^4) = s^4 +
    6*s^2*((1-b^2)*ps 2 ws) + 4*s*(-2*b*(1-b^2)*ps 3 ws) +
    3*((1-b^2)*ps 2 ws)^2 - 2*(1-b^2)*(1-3*b^2)*ps 4 ws := by
  induction ws generalizing s with
  | nil => simp [eval, ps]
  | cons w ws ih => simp only [eval, ps, ih]; ring

theorem ps_two_nonneg (ws : List ℝ) : 0 ≤ ps 2 ws := by
  induction ws with
  | nil => simp [ps]
  | cons w ws ih => exact add_nonneg (sq_nonneg w) ih

theorem ps_four_nonneg (ws : List ℝ) : 0 ≤ ps 4 ws := by
  induction ws with
  | nil => simp [ps]
  | cons w ws ih => exact add_nonneg (by positivity) ih

theorem sum_zero_of_ps_two_zero (ws : List ℝ) (h : ps 2 ws = 0) : ws.sum = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change w^2 + ps 2 ws = 0 at h
    have hw : w = 0 := by nlinarith [ps_two_nonneg ws, sq_nonneg w]
    have ht : ps 2 ws = 0 := by simpa [hw] using h
    simp [hw, ih ht]

def hit (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

theorem indicator_quartic (c x : ℝ) (hc : 0 ≤ c) :
    2*c^3*x+2*c^2*x^2-x^4 ≤ 4*c^4*hit x := by
  by_cases hx : 0 ≤ x
  · rw [hit, ite_eq_left hx]
    have h₁ := mul_nonneg (mul_nonneg hx (sq_nonneg (x-c))) (show 0 ≤ x+2*c by linarith)
    have h₂ := mul_nonneg (sq_nonneg c) (sq_nonneg (x-2*c))
    nlinarith only [h₁,h₂]
  · rw [hit, ite_eq_right hx]
    have hn : 0 ≤ -x := by linarith
    have h₁ := mul_nonneg (mul_nonneg hn (sq_nonneg (-x-c))) (show 0 ≤ -x+2*c by linarith)
    have h₂ := mul_nonneg (sq_nonneg c) (sq_nonneg x)
    nlinarith only [h₁,h₂]

theorem averaged_quartic (b c : ℝ) (ws : List ℝ) (s : ℝ)
    (hl : -1 ≤ b) (hr : b ≤ 1) (hc : 0 ≤ c) :
    2*c^3*eval b ws s (fun x => x) + 2*c^2*eval b ws s (fun x=> x^2) -
    eval b ws s (fun x=> x^4) ≤ 4*c^4*eval b ws s hit := by
  induction ws generalizing s with
  | nil => exact indicator_quartic c s hc
  | cons w ws ih =>
    simp only [eval]
    have h₁ := mul_le_mul_of_nonneg_left (ih (s+w*(1-b))) (show 0 ≤ (1+b)/2 by linarith)
    have h₂ := mul_le_mul_of_nonneg_left (ih (s+w*(-1-b))) (show 0 ≤ (1-b)/2 by linarith)
    linarith only [h₁,h₂]

theorem tilted_one_twelfth (b : ℝ) (ws : List ℝ)
    (hb : |b| ≤ 1/2) (hw : ws.sum ≠ 0) :
    (1:ℝ)/12 ≤ eval b ws 0 hit := by
  obtain ⟨hl,hr⟩ := abs_le.mp hb
  have hb' : b^2 ≤ 1/4 := by nlinarith [mul_nonneg (show 0 ≤ b+1/2 by linarith) (show 0 ≤ 1/2-b by linarith)]
  have hp : 0 < ps 2 ws := lt_of_le_of_ne (ps_two_nonneg ws) (fun h => hw (sum_zero_of_ps_two_zero ws h.symm))
  let v := (1-b^2)*ps 2 ws
  have hv : 0 < v := mul_pos (by linarith) hp
  let c := Real.sqrt (3*v)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcsq : c^2 = 3*v := Real.sq_sqrt (by positivity)
  have hcfour : c^4 = 9*v^2 := by calc
    c^4 = (c^2)^2 := by ring
    _ = 9*v^2 := by rw [hcsq]; ring
  have hcumul : 0 ≤ 2*(1-b^2)*(1-3*b^2)*ps 4 ws :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (ps_four_nonneg _)
  have h2 : eval b ws 0 (fun x=> x^2) = v := by simpa [v] using moment_two b ws 0
  have h4 : eval b ws 0 (fun x=> x^4) ≤ 3*v^2 := by
    rw [moment_four]; simp only [zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, zero_add]; dsimp [v]; linarith only [hcumul]
  have H := averaged_quartic b c ws 0 (by linarith) (by linarith) hc
  rw [moment_one, h2, hcsq, hcfour] at H
  have key : v^2 ≤ (12 * eval b ws 0 hit)*v^2 := by nlinarith only [H,h4]
  have bound : 1 ≤ 12*eval b ws 0 hit :=
    (mul_le_mul_iff_left₀ (sq_pos_of_pos hv)).mp (by simpa using key)
  linarith

#print axioms moment_four
#print axioms tilted_one_twelfth
end QRAC.LogLower
