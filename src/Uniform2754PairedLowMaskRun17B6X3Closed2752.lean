import Uniform2754PairedLowMaskRun17B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.MaskRun17B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem part3 : test raw offers 3 3 = true := by decide +kernel
theorem fits3 : MaskColumns.fitsSlice mask raw 3 3 = true := by decide +kernel
#print axioms fits3
#print axioms part3
end Alias29.PairLite.Tape.P1.Compact.MaskRun17B6
