import GraphCodeBridge
import TwoProbe

namespace QRAC
theorem witness_chords_agree :
    TwoProbe.chords = List.ofFn GraphCode.Witness.chords := by decide

theorem witness_columns_agree :
    TwoProbe.columns = GraphCode.Witness.columns.toList := by decide

#print axioms witness_chords_agree
#print axioms witness_columns_agree
end QRAC
