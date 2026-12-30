import Uniform2754PairedLowMaskRun17B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.MaskRun17B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem part0 : test raw offers 0 9 = true := by decide +kernel
theorem fits0 : MaskColumns.fitsSlice mask raw 0 9 = true := by decide +kernel
#print axioms fits0
#print axioms part0
end Alias29.PairLite.Tape.P1.Compact.MaskRun17B2
