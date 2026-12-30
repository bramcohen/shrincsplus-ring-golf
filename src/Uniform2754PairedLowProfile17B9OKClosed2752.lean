import ShrinkExactRows2752
import Uniform2754PairedLowProfile17B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.ClosedProfile17B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem checked : Verified 9 17 8 data := by
  apply (exactData_iff 9 17 8 high).mpr
  decide +kernel
#print axioms checked
theorem at8 : Verified 8 17 8 data := checked
#print axioms at8
theorem at10 : Verified 10 17 8 data := checked
#print axioms at10
end Alias29.PairLite.Tape.P1.Compact.ClosedProfile17B9
