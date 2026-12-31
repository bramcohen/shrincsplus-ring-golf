import Uniform2754OutsideTripleOwnerSchedule
import Uniform2754OutsideTripleExceptionPin
import Uniform2754OrdinaryHistoryCarrier
import Uniform2754OrdinaryHistoryProbe
import Uniform2754OutsideTripleWindowBill
import Uniform2754OutsideTripleDepleteWholeTable
import Uniform2754OutsideTripleRepairPivot
import Uniform2754OutsideTripleDepleteProbe
import Uniform2754OutsideTripleRepairGreedy
import Alias29ContactsReturn
import Uniform2754OrdinaryHistorySource
import Uniform2754OutsideTripleOverlapLeft
import Uniform2754OutsideTripleOverlapRight
import Uniform2754OutsideTripleRepairIID
import Uniform2754OutsideTripleDepleteTable
import Uniform2754OutsideTripleHeterogeneous
import Alias29ContactsDrawAll
import Uniform2754OutsideTripleWindowRate
import Uniform2754OutsideTripleWindowOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Contacts Batch Function Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000
structure Traffic (n : ℕ) extends Schedule n where
 starts : Fin n → Finset ℕ
 centers : Fin n → Finset ℕ
 startsLt : ∀ i, ∀ j∈starts i,j<44
 centersLe : ∀ i, ∀ j∈centers i,j≤44
 trace : ∀ i j, j+1∈centers i → j∈centers i ∨ j∈starts i
namespace Traffic
variable {n : ℕ} (D : Traffic n)
variable {k : Fin 3} {r : Ticket} {a : Bucket n} {t b : ℕ} {i : Fin n}
end Traffic
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
