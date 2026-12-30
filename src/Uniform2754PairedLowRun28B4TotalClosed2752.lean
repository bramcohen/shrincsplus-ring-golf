import Uniform2754PairedLowRun28B4Row0Closed2752
import Uniform2754PairedLowRun28B4Row1Closed2752
import Uniform2754PairedLowRun28B4Row2Closed2752
import Uniform2754PairedLowRun28B4Row3Closed2752
import Uniform2754PairedLowRun28B4Row4Closed2752
import Uniform2754PairedLowRun28B4Row5Closed2752
import Uniform2754PairedLowRun28B4Row6Closed2752
import Uniform2754PairedLowRun28B4Row7Closed2752
import Uniform2754PairedLowRun28B4Row8Closed2752

namespace Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

theorem offers_eq : offers = Run28B4.offers := by
  apply MaskAudit.total
  · exact MaskAudit.nine (fun x => MaskAudit.row offers Run28B4.offers x = true)
      row0 row1 row2 row3 row4 row5 row6 row7 row8
  · intro x y z h
    unfold offers MaskColumns.offers
    exact if_neg h
  · intro t y z
    rfl
  · apply MaskAudit.nine
    all_goals intro t z; rfl
  · apply MaskAudit.nine
    all_goals apply MaskAudit.nine
    all_goals intro t; rfl
#print axioms offers_eq

theorem enormous_eq : enormous = Run28B4.enormous := by decide +kernel
#print axioms enormous_eq

theorem result_agrees : result = Run28B4.result := by
  unfold result Run28B4.result
  rw [offers_eq, enormous_eq] <;> rfl
#print axioms result_agrees

end Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
