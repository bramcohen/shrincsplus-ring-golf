import Uniform2754PairedLowWidthRun25B2Wide2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem rows15To16 : MaskColumns.fitsRows mask raw 15 16 = true := by decide +kernel
#print axioms rows15To16
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B2
