import Uniform2754LateWeightedReceipts
import Uniform2754LateWeightedBillR30K2N73
import Uniform2754LateWeightedBillR31K2N73
import Uniform2754LateWeightedBillR32K2N77

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Billing
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

def cellsHighBlock54 : List High := [
  ⟨2,73,30,3,2⟩,
  ⟨2,73,30,4,2⟩,
  ⟨2,73,30,5,2⟩,
  ⟨2,73,30,6,2⟩,
  ⟨2,73,30,7,2⟩,
  ⟨2,73,30,8,2⟩,
  ⟨2,73,30,9,2⟩,
  ⟨2,73,30,10,2⟩,
  ⟨2,73,30,11,2⟩,
  ⟨2,73,31,3,2⟩,
  ⟨2,73,31,4,2⟩,
  ⟨2,73,31,5,2⟩,
  ⟨2,73,31,6,2⟩,
  ⟨2,73,31,7,2⟩,
  ⟨2,73,31,8,2⟩,
  ⟨2,73,31,9,2⟩,
  ⟨2,73,31,10,2⟩,
  ⟨2,73,31,11,2⟩,
  ⟨2,77,32,9,2⟩,
  ⟨2,77,32,10,2⟩,
  ⟨2,77,32,11,2⟩]

theorem checkedHighBlock54 : Checked High.valid cellsHighBlock54 :=
  Checked.cons (P := High.valid) (e := ⟨2,73,30,3,2⟩) Fast.R30K2N73.paid3 (
  Checked.cons (P := High.valid) (e := ⟨2,73,30,4,2⟩) Fast.R30K2N73.paid4 (
  Checked.cons (P := High.valid) (e := ⟨2,73,30,5,2⟩) Fast.R30K2N73.paid5 (
  Checked.cons (P := High.valid) (e := ⟨2,73,30,6,2⟩) Fast.R30K2N73.paid6 (
  Checked.cons (P := High.valid) (e := ⟨2,73,30,7,2⟩) Fast.R30K2N73.paid7 (
  Checked.cons (P := High.valid) (e := ⟨2,73,30,8,2⟩) Fast.R30K2N73.paid8 (
  Checked.cons (P := High.valid) (e := ⟨2,73,30,9,2⟩) Fast.R30K2N73.paid9 (
  Checked.cons (P := High.valid) (e := ⟨2,73,30,10,2⟩) Fast.R30K2N73.paid10 (
  Checked.cons (P := High.valid) (e := ⟨2,73,30,11,2⟩) Fast.R30K2N73.paid11 (
  Checked.cons (P := High.valid) (e := ⟨2,73,31,3,2⟩) Fast.R31K2N73.paid3 (
  Checked.cons (P := High.valid) (e := ⟨2,73,31,4,2⟩) Fast.R31K2N73.paid4 (
  Checked.cons (P := High.valid) (e := ⟨2,73,31,5,2⟩) Fast.R31K2N73.paid5 (
  Checked.cons (P := High.valid) (e := ⟨2,73,31,6,2⟩) Fast.R31K2N73.paid6 (
  Checked.cons (P := High.valid) (e := ⟨2,73,31,7,2⟩) Fast.R31K2N73.paid7 (
  Checked.cons (P := High.valid) (e := ⟨2,73,31,8,2⟩) Fast.R31K2N73.paid8 (
  Checked.cons (P := High.valid) (e := ⟨2,73,31,9,2⟩) Fast.R31K2N73.paid9 (
  Checked.cons (P := High.valid) (e := ⟨2,73,31,10,2⟩) Fast.R31K2N73.paid10 (
  Checked.cons (P := High.valid) (e := ⟨2,73,31,11,2⟩) Fast.R31K2N73.paid11 (
  Checked.cons (P := High.valid) (e := ⟨2,77,32,9,2⟩) Fast.R32K2N77.paid9 (
  Checked.cons (P := High.valid) (e := ⟨2,77,32,10,2⟩) Fast.R32K2N77.paid10 (
  Checked.cons (P := High.valid) (e := ⟨2,77,32,11,2⟩) Fast.R32K2N77.paid11 (
  Checked.nil)))))))))))))))))))))

end Billing
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
