import Uniform2754PairedLowWidthRun16B10Wide2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem rows12To15 : MaskColumns.fitsRows mask raw 12 15 = true := by decide +kernel
#print axioms rows12To15
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B10
