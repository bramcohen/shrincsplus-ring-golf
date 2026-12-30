import Uniform2754PairedLowRun28B4Closed2752

namespace Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

theorem digits : coherentCheck offers = true := by decide +kernel
#print axioms digits
theorem broadOK : wideTest 28 raw enormous = true := by decide +kernel
#print axioms broadOK
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(28+1)) = true := by
  decide +kernel
#print axioms wideFits

end Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
