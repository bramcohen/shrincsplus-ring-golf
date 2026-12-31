import Uniform2754PairedLowWidthRun24B10Wide2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem rows63To66 : MaskColumns.fitsRows mask raw 63 66 = true := by decide +kernel
#print axioms rows63To66
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
