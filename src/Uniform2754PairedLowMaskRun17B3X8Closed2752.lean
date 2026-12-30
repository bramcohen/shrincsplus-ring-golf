import Uniform2754PairedLowMaskRun17B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.MaskRun17B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem part8 : test raw offers 8 1 = true := by decide +kernel
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
#print axioms part8
end Alias29.PairLite.Tape.P1.Compact.MaskRun17B3
