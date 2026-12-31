import Uniform2754PairedLowWidthRun20B10Wide2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem rows15To18 : MaskColumns.fitsRows mask raw 15 18 = true := by decide +kernel
#print axioms rows15To18
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B10
