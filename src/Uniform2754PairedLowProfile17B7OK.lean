import ShrinkExactRows2752
import Uniform2754PairedLowProfile17B7
namespace Alias29.PairLite.Tape.P1.Compact.Profile17B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem checked : Verified 7 17 8 data := by
  apply (exactData_iff 7 17 8 high).mpr
  decide +kernel
theorem at2 : Verified 2 17 8 data := checked
theorem at3 : Verified 3 17 8 data := checked
theorem at4 : Verified 4 17 8 data := checked
theorem at5 : Verified 5 17 8 data := checked
theorem at6 : Verified 6 17 8 data := checked
end Alias29.PairLite.Tape.P1.Compact.Profile17B7
