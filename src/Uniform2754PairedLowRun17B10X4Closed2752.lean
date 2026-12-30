import Uniform2754PairedLowRun17B10Closed2752

namespace Alias29.PairLite.Tape.P1.Compact.ClosedRun17B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

theorem part4 : test raw offers 4 5 = true := by decide +kernel
#print axioms part4
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4

end Alias29.PairLite.Tape.P1.Compact.ClosedRun17B10
