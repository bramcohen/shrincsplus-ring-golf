import Uniform2754PairedLowRun17B10Closed2752

namespace Alias29.PairLite.Tape.P1.Compact.ClosedRun17B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

theorem part0 : test raw offers 0 4 = true := by decide +kernel
#print axioms part0
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0

end Alias29.PairLite.Tape.P1.Compact.ClosedRun17B10
