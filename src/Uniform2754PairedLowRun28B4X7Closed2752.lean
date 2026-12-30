import Uniform2754PairedLowRun28B4Closed2752

namespace Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

theorem part7 : test raw offers 7 1 = true := by decide +kernel
#print axioms part7
theorem fits7 : MaskColumns.fitsSlice mask raw 7 1 = true := by decide +kernel
#print axioms fits7

end Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
