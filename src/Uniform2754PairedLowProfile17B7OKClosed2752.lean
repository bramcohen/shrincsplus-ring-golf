import ShrinkExactRows2752
import Uniform2754PairedLowProfile17B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.ClosedProfile17B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem checked : Verified 7 17 8 data := by
  apply (exactData_iff 7 17 8 high).mpr
  decide +kernel
#print axioms checked
theorem at2 : Verified 2 17 8 data := checked
#print axioms at2
theorem at3 : Verified 3 17 8 data := checked
#print axioms at3
theorem at4 : Verified 4 17 8 data := checked
#print axioms at4
theorem at5 : Verified 5 17 8 data := checked
#print axioms at5
theorem at6 : Verified 6 17 8 data := checked
#print axioms at6
end Alias29.PairLite.Tape.P1.Compact.ClosedProfile17B7
