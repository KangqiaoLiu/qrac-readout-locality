import LocalCode
import CertificateAgrees
import SemanticN

namespace QRAC.GraphCode.Witness

theorem allConcreteRanksCertified : AllRanksCertified TwoProbe.rNat := by
  intro s hs
  simpa only [colList_eq, ← QRAC.witness_columns_agree, ← TwoProbe.colsEq, walk, TwoProbe.walkN]
    using TwoProbe.shortestN s hs

/-- The 23-bit encoder selects a nearest graph-code word for the masked input. -/
noncomputable def actualEncode : (Edge → Bool) → Message :=
  makeEncoder (fun x => (certified_nearest_message TwoProbe.rNat allConcreteRanksCertified x).1)

theorem actualEncode_exact (x : Edge → Bool) :
    hammingDist (encodeWord (actualEncode x)) x = goalRank TwoProbe.rNat x :=
  makeEncoder_exact _ x

theorem actualEncode_nearest (x : Edge → Bool) (m : Message) :
    hammingDist (encodeWord (actualEncode x)) x ≤ hammingDist (encodeWord m) x := by
  rw [actualEncode_exact]
  exact (certified_nearest_message TwoProbe.rNat allConcreteRanksCertified x).2 m

#print axioms allConcreteRanksCertified
#print axioms actualEncode_exact
#print axioms actualEncode_nearest

end QRAC.GraphCode.Witness
