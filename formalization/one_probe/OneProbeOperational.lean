import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace QRAC.OneProbe.Operational
variable {I J S : Type*} [Fintype I] [Fintype J] [Fintype S] [DecidableEq I] [DecidableEq J]

abbrev Word (A : Type*) := A → Bool
def sign (b : Bool) : ℝ := if b then 1 else -1
@[simp] theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
@[simp] theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

def flip (i : I) : Word I ≃ Word I where
  toFun x := Function.update x i (!(x i))
  invFun x := Function.update x i (!(x i))
  left_inv x := by ext j; by_cases h : j=i <;> simp_all [Function.update]
  right_inv x := by ext j; by_cases h : j=i <;> simp_all [Function.update]

private theorem sum_sign (i : I) : (∑ x : Word I, sign (x i)) = 0 := by
  have h := Equiv.sum_comp (flip i) (fun x => sign (x i))
  have hflip (b : Bool) : sign (!b) = -(sign b) := by cases b <;> norm_num [sign]
  simp only [flip, Equiv.coe_fn_mk, Function.update_self, hflip, sum_neg_distrib] at h
  linarith

private theorem sum_cross (i j : I) :
    (∑ x : Word I, sign (x i) * sign (x j)) =
      if i=j then (Fintype.card (Word I) : ℝ) else 0 := by
  by_cases hij : i=j
  · subst j; simp [← pow_two]
  · rw [ite_eq_right hij]
    have h := Equiv.sum_comp (flip i) (fun x => sign (x i) * sign (x j))
    have hflip (b : Bool) : sign (!b) = -(sign b) := by cases b <;> norm_num [sign]
    simp only [flip, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne (Ne.symm hij),
      hflip, neg_mul, sum_neg_distrib] at h
    linarith

private theorem moment (a : I → ℝ) :
    (∑ x : Word I, (∑ i, sign (x i)*a i)^2) =
      (Fintype.card (Word I) : ℝ) * ∑ i, a i ^ 2 := by
  calc
    _ = ∑ x : Word I, ∑ i, ∑ j, (sign (x i)*sign (x j)) * (a i*a j) := by
      refine sum_congr rfl fun x _ => ?_
      rw [pow_two, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, (∑ x : Word I, sign (x i)*sign (x j)) * (a i*a j) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp_rw [sum_mul]
    _ = _ := by
      simp only [sum_cross, ite_mul, zero_mul]
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp [Finset.sum_ite_eq, pow_two]

private theorem cs {A : Type*} [Fintype A] (f : A → ℝ) (h : ∀ j, 0 ≤ f j) :
    (∑ j, f j) ≤ Real.sqrt ((Fintype.card A : ℝ) * ∑ j, (f j)^2) := by
  rw [Real.le_sqrt (sum_nonneg fun j _ => h j) (by positivity)]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset A) (fun _ => (1 : ℝ)) f

private theorem absSum_bound (a : I → ℝ) :
    (∑ x : Word I, |∑ i, sign (x i)*a i|) ≤
      (Fintype.card (Word I) : ℝ) * Real.sqrt (∑ i, (a i)^2) := by
  refine (cs (fun x : Word I => |∑ i, sign (x i)*a i|) (fun _ => abs_nonneg _)).trans_eq ?_
  simp only [sq_abs]
  rw [moment, ← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Fintype.card (Word I))]

/-- A finite shared seed independent of inputs, a conditional distribution on entire
messages (stored bits can be correlated), and arbitrary private Bernoulli output
channels whose only message dependence is via one stored bit. -/
structure Protocol (I J S : Type*) [Fintype J] [DecidableEq J] [Fintype S] where
  seed : S → ℝ
  seed_nonneg : ∀ z, 0 ≤ seed z
  seed_sum : ∑ z, seed z = 1
  encode : S → Word I → Word J → ℝ
  encode_nonneg : ∀ z x b, 0 ≤ encode z x b
  encode_sum : ∀ z x, ∑ b, encode z x b = 1
  address : S → I → Option J
  response : S → I → Bool → ℝ
  response_nonneg : ∀ z i t, 0 ≤ response z i t
  response_le_one : ∀ z i t, response z i t ≤ 1

variable (P : Protocol I J S)
def probe (addr : Option J) (b : Word J) : Bool := addr.elim false b

def channelSuccess (P : Protocol I J S) (z : S) (x : Word I) (i : I) (b : Word J) : ℝ :=
  if x i then P.response z i (probe (P.address z i) b)
  else 1 - P.response z i (probe (P.address z i) b)

def successGivenSeed (z : S) (x : Word I) (i : I) : ℝ :=
  ∑ b, P.encode z x b * channelSuccess P z x i b

def success (x : Word I) (i : I) : ℝ := ∑ z, P.seed z * successGivenSeed P z x i

def bitMean (z : S) (x : Word I) (j : J) : ℝ := ∑ b, P.encode z x b * sign (b j)

omit [Fintype I] [DecidableEq I] in
theorem bitMean_abs_le_one (z : S) (x : Word I) (j : J) : |bitMean P z x j| ≤ 1 := by
  calc
    _ ≤ ∑ b, |P.encode z x b * sign (b j)| := Finset.abs_sum_le_sum_abs _ _
    _ = 1 := by simp only [abs_mul, abs_sign, mul_one]; simp_rw [abs_of_nonneg (P.encode_nonneg z x _)];
                exact P.encode_sum z x

def coeff (z : S) (i : I) (j : J) : ℝ :=
  if P.address z i = some j then P.response z i true - P.response z i false else 0

def offset (z : S) (i : I) : ℝ :=
  match P.address z i with
  | none => 2 * P.response z i false - 1
  | some _ => P.response z i false + P.response z i true - 1

omit [Fintype I] [DecidableEq I] in
theorem coeff_sum_sq_le_one (z : S) (i : I) : (∑ j, (coeff P z i j)^2) ≤ 1 := by
  cases h : P.address z i with
  | none => simp [coeff,h]
  | some j =>
    simp [coeff,h, pow_two]
    have h1 := P.response_nonneg z i true
    have h2 := P.response_nonneg z i false
    have h3 := P.response_le_one z i true
    have h4 := P.response_le_one z i false
    nlinarith [mul_nonneg (show 0 ≤ 1 - (P.response z i true - P.response z i false) by linarith)
      (show 0 ≤ 1 + (P.response z i true - P.response z i false) by linarith)]

omit [Fintype I] [DecidableEq I] in
theorem affineChannel (z : S) (i : I) (b : Word J) :
    2 * P.response z i (probe (P.address z i) b) - 1 =
      offset P z i + ∑ j, sign (b j) * coeff P z i j := by
  cases h : P.address z i with
  | none => simp [offset, coeff, probe,h]
  | some j =>
    cases hj : b j <;> simp [offset, coeff, probe,h,hj,sign] <;> ring

private theorem weighted_bias {A : Type*} [Fintype A] (w g : A → ℝ)
    (hw : ∑ a, w a = 1) :
    2 * (∑ a, w a * g a) - 1 = ∑ a, w a * (2 * g a - 1) := by
  simp_rw [mul_sub, mul_one, sum_sub_distrib, mul_left_comm _ (2:ℝ), ← mul_sum, hw]

omit [Fintype I] [DecidableEq I] in
theorem conditional_bias_identity (z : S) (x : Word I) (i : I) :
    2 * successGivenSeed P z x i - 1 =
      sign (x i) * (offset P z i + ∑ j, bitMean P z x j * coeff P z i j) := by
  have hi (b : Word J) :
      2 * channelSuccess P z x i b - 1 =
        sign (x i) * (2 * P.response z i (probe (P.address z i) b) - 1) := by
    cases hh : x i <;> simp [channelSuccess,sign,hh]; ring
  have haux : (∑ b, P.encode z x b * (offset P z i + ∑ j, sign (b j) * coeff P z i j)) =
       offset P z i + ∑ j, bitMean P z x j * coeff P z i j := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, P.encode_sum, one_mul]
    congr 1
    calc
      _ = ∑ b : Word J, ∑ j, (P.encode z x b * sign (b j)) * coeff P z i j := by
        simp_rw [mul_sum, mul_assoc]
      _ = _ := by rw [sum_comm]; simp_rw [bitMean, sum_mul]
  rw [successGivenSeed, weighted_bias _ _ (P.encode_sum z x)]
  simp_rw [hi, affineChannel, mul_left_comm (P.encode z x _) (sign (x i)), ← mul_sum, haux]

private theorem conditional_bias_sum_eq (z : S) :
    (∑ x : Word I, ∑ i : I, (2 * successGivenSeed P z x i - 1)) =
      ∑ j : J, ∑ x : Word I, bitMean P z x j * (∑ i : I, sign (x i)*coeff P z i j) := by
  simp_rw [conditional_bias_identity, mul_add, sum_add_distrib]
  have hzero : (∑ x : Word I, ∑ i, sign (x i) * offset P z i) = 0 := by
    rw [sum_comm]; simp_rw [← sum_mul, sum_sign, zero_mul, sum_const_zero]
  rw [hzero,zero_add]
  calc
    _ = ∑ x : Word I, ∑ j : J, ∑ i : I, bitMean P z x j * (sign (x i)*coeff P z i j) := by
      refine sum_congr rfl fun x _ => ?_
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ = _ := by rw [sum_comm]; simp_rw [mul_sum]

theorem conditional_bias_sum_bound (z : S) :
    (∑ x : Word I, ∑ i : I, (2 * successGivenSeed P z x i - 1)) ≤
      (Fintype.card (Word I) : ℝ) * Real.sqrt ((Fintype.card J : ℝ) * Fintype.card I) := by
  rw [conditional_bias_sum_eq]
  have hs : (∑ j : J, ∑ i : I, (coeff P z i j)^2) ≤ (Fintype.card I : ℝ) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _ : I, (1 : ℝ) := sum_le_sum fun i _ => coeff_sum_sq_le_one P z i
      _ = _ := by simp
  calc
    _ ≤ ∑ j : J, ∑ x : Word I, |∑ i : I, sign (x i)*coeff P z i j| := by
      refine sum_le_sum fun j _ => sum_le_sum fun x _ => ?_
      calc
        _ ≤ |bitMean P z x j * (∑ i : I, sign (x i)*coeff P z i j)| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (bitMean_abs_le_one P z x j) (abs_nonneg _)
    _ ≤ ∑ j : J, (Fintype.card (Word I) : ℝ) * Real.sqrt (∑ i : I, (coeff P z i j)^2) :=
      sum_le_sum fun j _ => absSum_bound (fun i => coeff P z i j)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (cs (fun j : J => Real.sqrt (∑ i : I, (coeff P z i j)^2))
        (fun _ => Real.sqrt_nonneg _)).trans (Real.sqrt_le_sqrt ?_)
      rw [show (∑ j : J, Real.sqrt (∑ i : I, (coeff P z i j)^2)^2) =
              ∑ j : J, ∑ i : I, (coeff P z i j)^2 by
        exact sum_congr rfl fun j _ => Real.sq_sqrt (by positivity)]
      exact mul_le_mul_of_nonneg_left hs (by positivity)

variable [Nonempty I]

noncomputable def meanBias : ℝ :=
  (∑ x : Word I, ∑ i : I, (2 * success P x i - 1)) /
    ((Fintype.card (Word I) : ℝ) * Fintype.card I)

theorem classical_one_probe_meanBias_le :
    meanBias P ≤ Real.sqrt ((Fintype.card J : ℝ) / Fintype.card I) := by
  have hi : 0 < (Fintype.card I : ℝ) := by positivity
  have hpos : 0 < (Fintype.card (Word I) : ℝ) * Fintype.card I := by positivity
  have hR : Real.sqrt ((Fintype.card J : ℝ) * Fintype.card I) =
      Real.sqrt ((Fintype.card J : ℝ) / Fintype.card I) * Fintype.card I := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hi)]
    rw [Real.sq_sqrt hi.le]
  unfold meanBias
  rw [div_le_iff₀ hpos]
  simp_rw [success, weighted_bias _ _ P.seed_sum]
  have hsum : (∑ x : Word I, ∑ i : I, ∑ z : S, P.seed z * (2 * successGivenSeed P z x i - 1)) =
    ∑ z : S, P.seed z * ∑ x : Word I, ∑ i : I, (2 * successGivenSeed P z x i - 1) := by
    calc
      _ = ∑ x : Word I, ∑ z : S, ∑ i : I, P.seed z * (2 * successGivenSeed P z x i - 1) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := by rw [sum_comm]; simp_rw [mul_sum]
  rw [hsum]
  calc
    _ ≤ ∑ z, P.seed z * ((Fintype.card (Word I) : ℝ) *
        Real.sqrt ((Fintype.card J : ℝ) * Fintype.card I)) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (conditional_bias_sum_bound P z) (P.seed_nonneg z)
    _ = _ := by rw [← sum_mul, P.seed_sum, one_mul, hR]; ring

/-- Every uniform worst-case success guarantee is at most the square-root benchmark. -/
theorem classical_one_probe_worst_success_le (p : ℝ) (hp : ∀ x i, p ≤ success P x i) :
    p ≤ (1 + Real.sqrt ((Fintype.card J : ℝ) / Fintype.card I)) / 2 := by
  have hpos : 0 < (Fintype.card (Word I) : ℝ) * Fintype.card I := by positivity
  have hmean : 2 * p - 1 ≤ meanBias P := by
    apply (le_div_iff₀ hpos).mpr
    calc
      _ = ∑ _x : Word I, ∑ _i : I, (2 * p - 1) := by simp; ring
      _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun i _ => by linarith [hp x i]
  linarith [classical_one_probe_meanBias_le P]

#print axioms conditional_bias_identity
#print axioms classical_one_probe_meanBias_le
#print axioms classical_one_probe_worst_success_le
end QRAC.OneProbe.Operational
