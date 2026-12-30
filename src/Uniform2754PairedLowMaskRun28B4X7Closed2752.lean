import Uniform2754PairedLowMaskRun28B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.MaskRun28B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem part7 : test raw offers 7 1 = true := by decide +kernel
theorem fits7 : MaskColumns.fitsSlice mask raw 7 1 = true := by decide +kernel
#print axioms fits7
#print axioms part7
end Alias29.PairLite.Tape.P1.Compact.MaskRun28B4
