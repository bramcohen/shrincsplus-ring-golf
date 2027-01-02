import Uniform2754PairedLowWidthRun26B6Wide2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem rows2To5 : MaskColumns.fitsRows mask raw 2 5 = true := by decide +kernel
#print axioms rows2To5
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B6
