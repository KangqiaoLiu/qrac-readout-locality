import ProtocolEndpoint
import OneProbeMeasure
open MeasureTheory
namespace QRAC.GraphCode.Witness
open QRAC.OneProbe.Operational
noncomputable section
/-- At this same input and memory size, two classical accesses suffice and
one cannot suffice. The lower obstruction allows an arbitrary common
probability space, stochastic encoding of the whole message, and binary
stochastic output conditioned on the possibly absent single probe. -/
theorem two_reads_suffice_one_does_not {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ((∀ x i, QRAC.GraphCode.Witness.success x i = 1385/1536) ∧
     (1+Real.sqrt (23/36))/2 < (1385/1536:ℝ)) ∧
    (∀ (P : Ω → SeedStrategy Edge (Fin 23)) (p : ℝ),
       (∀ x i, AEStronglyMeasurable (fun z => successGivenSeed (P z) () x i) μ) →
       (∀ x i, p ≤ ∫z, successGivenSeed (P z) () x i ∂μ) →
       p ≤ (1+Real.sqrt (23/36))/2) := by
  refine ⟨⟨exact_success,sqrt_gap⟩,?_⟩
  intro P p hm hp
  simpa [Edge] using classical_one_probe_arbitrary_seed μ P hm p hp
#print axioms two_reads_suffice_one_does_not
end
end QRAC.GraphCode.Witness
