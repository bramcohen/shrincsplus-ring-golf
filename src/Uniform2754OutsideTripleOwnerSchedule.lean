import Uniform2754OutsideTripleRepairPivot
import Uniform2754OutsideTripleDepleteProbe
import Uniform2754OutsideTripleRepairGreedy
import Alias29ContactsReturn
import Uniform2754OrdinaryHistorySource
import Uniform2754OutsideTripleWindowBill
import Uniform2754OutsideTripleDepleteWholeTable
import Uniform2754OutsideTripleExceptionPin
import Uniform2754OutsideTripleOverlapLeft
import Uniform2754OutsideTripleOverlapRight
import Uniform2754OutsideTripleRepairIID
import Uniform2754OutsideTripleDepleteTable
import Uniform2754OutsideTripleHeterogeneous
import Alias29ContactsDrawAll
import Uniform2754OutsideTripleWindowRate
import Uniform2754OutsideTripleWindowOffer
import Uniform2754OutsideTripleInteriorMark
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
variable {n t b : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ}
structure Schedule (n : ℕ) where
 times : Fin n → Finset ℕ
 limit : ∀ i, ∀ j ∈ times i, j < 44
 single : ∀ j, (univ.filter fun i => j ∈ times i).card ≤ 1
namespace Schedule
variable (S : Schedule n)
end Schedule
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
