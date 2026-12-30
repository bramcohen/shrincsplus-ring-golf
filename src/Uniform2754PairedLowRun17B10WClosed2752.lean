import Uniform2754PairedLowRun17B10Closed2752

namespace Alias29.PairLite.Tape.P1.Compact.ClosedRun17B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

theorem digits : coherentCheck offers = true := by decide +kernel
#print axioms digits
theorem broadOK : wideTest 17 raw enormous = true := by decide +kernel
#print axioms broadOK
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by
  decide +kernel
#print axioms wideFits

end Alias29.PairLite.Tape.P1.Compact.ClosedRun17B10
