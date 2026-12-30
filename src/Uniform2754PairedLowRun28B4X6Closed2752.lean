import Uniform2754PairedLowRun28B4Closed2752

namespace Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

theorem part6 : test raw offers 6 1 = true := by decide +kernel
#print axioms part6
theorem fits6 : MaskColumns.fitsSlice mask raw 6 1 = true := by decide +kernel
#print axioms fits6

end Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
