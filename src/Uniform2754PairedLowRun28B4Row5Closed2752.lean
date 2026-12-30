import Uniform2754PairedLowRun28B4Closed2752
import Uniform2754PairedLowRun28B4
import ShrinkMaskAudit2752

namespace Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

theorem row5 :
    MaskAudit.row offers Run28B4.offers 5 = true := by decide +kernel
#print axioms row5

end Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
