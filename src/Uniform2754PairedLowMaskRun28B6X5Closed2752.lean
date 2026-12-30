import Uniform2754PairedLowMaskRun28B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.MaskRun28B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem part5 : test raw offers 5 2 = true := by decide +kernel
theorem fits5 : MaskColumns.fitsSlice mask raw 5 2 = true := by decide +kernel
#print axioms fits5
#print axioms part5
end Alias29.PairLite.Tape.P1.Compact.MaskRun28B6
