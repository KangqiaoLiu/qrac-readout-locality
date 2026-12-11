import LocalCodeExact
import UniformSyndrome
import QRACSharedSymmetry
open scoped BigOperators
namespace QRAC.GraphCode.Witness
open QRAC.SharedSymmetry
noncomputable section
abbrev Input := Edge → Bool
def wordOut (x : Input) : Input := encodeWord (actualEncode x)
/-- Encoding takes all inputs; query address is not an encoder argument. -/
def encodeSeed (x r : Input) (σ : Equiv.Perm Edge) : Message :=
  actualEncode (maskedInput x r σ)
def decodeSeed (m : Message) (r : Input) (σ : Equiv.Perm Edge) (i : Edge) : Bool :=
  (probe m (queryAddresses (σ i)).1 ^^ probe m (queryAddresses (σ i)).2) ^^ r (σ i)
theorem actual_decoded (x r : Input) (σ : Equiv.Perm Edge) (i : Edge) :
    decodeSeed (encodeSeed x r σ) r σ i = decoded wordOut x r σ i := by
  change ((_ ^^ _) ^^ _) = (encodeWord _ _ ^^ _)
  rw [encodeWord_two_probes]
  rfl
def success (x : Input) (i : Edge) : ℝ :=
  (∑ σ : Equiv.Perm Edge, ∑ r : Input,
    if decodeSeed (encodeSeed x r σ) r σ i = x i then (1:ℝ) else 0) /
   ((Fintype.card (Equiv.Perm Edge):ℝ) * Fintype.card Input)
theorem sum_dist : (∑ y : Input, hammingDist (wordOut y) y) = 2^23*28992 := by
  simp only [wordOut, actualEncode_exact, goalRank]
  rw [syndrome_rank_total, QRAC.TwoProbe.rank_sum_list]
theorem seed_error (x : Input) (i : Edge) :
    (∑ σ : Equiv.Perm Edge, ∑ r : Input,
      if decodeSeed (encodeSeed x r σ) r σ i ≠ x i then (1:ℝ) else 0) /
         ((Fintype.card (Equiv.Perm Edge):ℝ) * Fintype.card Input) = 151/1536 := by
  simp_rw [actual_decoded]
  rw [uniform_mask_permutation_error]
  have hc : Fintype.card Edge=36 := by simp [Edge]
  have hx : Fintype.card Input=2^36 := by simp [Input,hc]
  have hdist : (∑ y : Input, (hammingDist (wordOut y) y : ℝ)) = 2^23*28992 := by exact_mod_cast sum_dist
  rw [hdist,hc,show Fintype.card (Word Edge)=2^36 from hx]
  norm_num
theorem exact_success (x : Input) (i : Edge) : success x i = 1385/1536 := by
  classical
  let D := ((Fintype.card (Equiv.Perm Edge):ℝ)*Fintype.card Input)
  have hD : D≠0 := by dsimp [D]; positivity
  have hzero (σ : Equiv.Perm Edge) (r : Input) :
     (if decodeSeed (encodeSeed x r σ) r σ i = x i then (1:ℝ) else 0) +
      (if decodeSeed (encodeSeed x r σ) r σ i ≠ x i then (1:ℝ) else 0) = 1 := by
    by_cases h : decodeSeed (encodeSeed x r σ) r σ i = x i <;> simp [h]
  have htot : (∑ σ : Equiv.Perm Edge, ∑ r : Input,
      if decodeSeed (encodeSeed x r σ) r σ i = x i then (1:ℝ) else 0)+
      (∑ σ : Equiv.Perm Edge, ∑ r : Input,
      if decodeSeed (encodeSeed x r σ) r σ i ≠ x i then (1:ℝ) else 0) = D := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, hzero]
    simp [D]
  have hq := congrArg (fun z : ℝ => z/D) htot
  simp only [add_div,div_self hD] at hq
  have he := seed_error x i
  change _/D = _ at he
  unfold success
  change _/D = _
  linarith
theorem sqrt_gap : (1+Real.sqrt (23/36))/2 < (1385/1536:ℝ) := by
  have hh := Real.sq_sqrt (show (0:ℝ)≤23/36 by norm_num)
  nlinarith [Real.sqrt_nonneg (23/36)]
/-- Actual public-coin protocol for all inputs and queries, with its exact finite-seed success. -/
theorem two_probe_shared_RAC :
    Fintype.card Edge = 36 ∧ Fintype.card (Fin 23) = 23 ∧
    (∀ (x : Input) (i : Edge), success x i = 1385/1536) ∧
    (∀ (x : Input) (i : Edge), (1+Real.sqrt (23/36))/2 < success x i) ∧
    (∀ (σ : Equiv.Perm Edge) (r : Input) (i : Edge) (m : Message),
      decodeSeed m r σ i =
       ((probe m (queryAddresses (σ i)).1 ^^ probe m (queryAddresses (σ i)).2) ^^ r (σ i))) := by
  refine ⟨by simp [Edge],by simp,exact_success,fun x i => ?_,fun _ _ _ _ => rfl⟩
  rw [exact_success]
  exact sqrt_gap
#print axioms two_probe_shared_RAC
end
end QRAC.GraphCode.Witness
