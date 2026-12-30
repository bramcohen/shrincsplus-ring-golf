import Uniform2754PairedLowMaskRun17B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.MaskRun17B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem digits : coherentCheck offers = true := by decide +kernel
#print axioms digits
theorem broadOK : wideTest 17 raw enormous = true := by decide +kernel
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by decide +kernel
#print axioms wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.MaskRun17B10
