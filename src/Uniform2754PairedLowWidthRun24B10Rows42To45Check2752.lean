import Uniform2754PairedLowWidthRun24B10Wide2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem rows42To45 : MaskColumns.fitsRows mask raw 42 45 = true := by decide +kernel
#print axioms rows42To45
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
