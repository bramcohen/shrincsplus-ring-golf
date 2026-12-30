import Uniform2754PairedLowMaskRun28B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.MaskRun28B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem part6 : test raw offers 6 3 = true := by decide +kernel
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
#print axioms part6
end Alias29.PairLite.Tape.P1.Compact.MaskRun28B10
