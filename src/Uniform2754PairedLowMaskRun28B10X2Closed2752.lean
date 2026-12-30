import Uniform2754PairedLowMaskRun28B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.MaskRun28B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem part2 : test raw offers 2 4 = true := by decide +kernel
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
#print axioms part2
end Alias29.PairLite.Tape.P1.Compact.MaskRun28B10
