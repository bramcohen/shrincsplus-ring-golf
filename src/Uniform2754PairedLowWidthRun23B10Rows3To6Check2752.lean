import Uniform2754PairedLowWidthRun23B10Wide2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem rows3To6 : MaskColumns.fitsRows mask raw 3 6 = true := by decide +kernel
#print axioms rows3To6
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B10
