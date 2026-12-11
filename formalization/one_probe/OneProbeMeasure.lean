import OneProbeOperational
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

open MeasureTheory
open scoped BigOperators
namespace QRAC.OneProbe.Operational

variable {I J Ω : Type*} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [MeasurableSpace Ω]
noncomputable section
/-- The entire encoder+decoder conditioned on the public randomness.
Unit is just the already fixed seed, not a restriction on Ω. -/
abbrev SeedStrategy (I J : Type*) [Fintype J] [DecidableEq J] := Protocol I J Unit

omit [Fintype I] [Nonempty I] [DecidableEq I] in
private theorem givenSeed_bounds (P : SeedStrategy I J) (x : Word I) (i : I) :
    0 ≤ successGivenSeed P () x i ∧ successGivenSeed P () x i ≤ 1 := by
  have hb (b : Word J) : 0≤channelSuccess P () x i b ∧ channelSuccess P () x i b≤1 := by
    unfold channelSuccess
    have hlo := P.response_nonneg () i (probe (P.address () i) b)
    have hhi := P.response_le_one () i (probe (P.address () i) b)
    split <;> constructor <;> linarith
  constructor
  · exact Finset.sum_nonneg fun b _ => mul_nonneg (P.encode_nonneg () x b) (hb b).1
  · calc
      _ ≤ ∑ b, P.encode () x b * 1 :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hb b).2 (P.encode_nonneg () x b)
      _ = _ := by simp [P.encode_sum]

/-- One classical probe cannot beat the square-root bound under *any* input-
independent probability law for the common seed. It is enough that each scalar
conditional success probability is (almost-everywhere strongly) measurable. -/
theorem classical_one_probe_arbitrary_seed (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → SeedStrategy I J)
    (hm : ∀ x i, AEStronglyMeasurable (fun z => successGivenSeed (P z) () x i) μ)
    (p : ℝ) (hp : ∀ x i, p ≤ ∫ z, successGivenSeed (P z) () x i ∂μ) :
    p ≤ (1+Real.sqrt ((Fintype.card J:ℝ)/Fintype.card I))/2 := by
  let f (x : Word I) (i : I) (z : Ω) : ℝ := 2*successGivenSeed (P z) () x i-1
  have hsucc (x : Word I) (i : I) :
      Integrable (fun z => successGivenSeed (P z) () x i) μ :=
    Integrable.of_bound (hm x i) 1 (Filter.Eventually.of_forall (fun z => by
      rw [Real.norm_of_nonneg (givenSeed_bounds (P z) x i).1]
      exact (givenSeed_bounds (P z) x i).2))
  have hf (x : Word I) (i : I) : Integrable (f x i) μ :=
    ((hsucc x i).const_mul 2).sub (integrable_const 1)
  have hint (x : Word I) (i : I) : 2*p-1 ≤ ∫z, f x i z ∂μ := by
    dsimp only [f]
    rw [integral_sub ((hsucc x i).const_mul 2) (integrable_const 1), integral_const_mul,integral_const]
    simpa using (show 2*p-1 ≤ 2*(∫z, successGivenSeed (P z) () x i ∂μ)-1 by linarith [hp x i])
  have hline (x : Word I) : Integrable (fun z => ∑ i, f x i z) μ :=
    integrable_finsetSum _ (fun i _ => hf x i)
  let A := (Fintype.card (Word I):ℝ)
  let m := (Fintype.card J:ℝ)
  let n := (Fintype.card I:ℝ)
  have hA : 0<A := by dsimp [A]; positivity
  have hn : 0<n := by dsimp [n]; positivity
  have htotal : A*n*(2*p-1) ≤ A*Real.sqrt (m*n) := calc
    _ = ∑ _x : Word I, ∑ _i : I, (2*p-1) := by simp [A,n]; ring
    _ ≤ ∑ x : Word I, ∑ i : I, ∫z, f x i z ∂μ :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hint x i
    _ = ∫z, ∑ x : Word I, ∑ i : I, f x i z ∂μ := by
      rw [integral_finsetSum _ (fun x _ => hline x)]
      exact Finset.sum_congr rfl fun x _ => (integral_finsetSum _ (fun i _ => hf x i)).symm
    _ ≤ ∫_ : Ω, A*Real.sqrt (m*n) ∂μ := by
      apply integral_mono (integrable_finsetSum _ (fun x _ => hline x)) (integrable_const _)
      intro z; exact conditional_bias_sum_bound (P z) ()
    _ = _ := by simp
  have hroot : Real.sqrt (m*n) = Real.sqrt (m/n)*n := by
    have hm0 : 0 ≤ m := by dsimp [m]; positivity
    rw [Real.sqrt_mul hm0,Real.sqrt_div hm0]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hn)]
    rw [Real.sq_sqrt hn.le]
  rw [hroot, mul_assoc] at htotal
  have hsmall := (le_of_mul_le_mul_left htotal hA)
  change p ≤ (1+Real.sqrt (m/n))/2
  have hadd : 2*p-1 ≤ Real.sqrt (m/n) := by
    rw [mul_comm n] at hsmall
    exact le_of_mul_le_mul_right hsmall hn
  linarith
#print axioms classical_one_probe_arbitrary_seed
end
end QRAC.OneProbe.Operational
