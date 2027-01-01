import Uniform2754PairedLowWidthRun26B7Wide2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem rows5To9 : MaskColumns.fitsRows mask raw 5 9 = true := by decide +kernel
#print axioms rows5To9
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B7
