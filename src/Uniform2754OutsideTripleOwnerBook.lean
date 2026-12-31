import Uniform2754OutsideTripleInteriorMark
import Uniform2754OutsideTripleOwnerSchedule
import Uniform2754OutsideTripleWindowBill
import Uniform2754OutsideTripleDepleteWholeTable
import Uniform2754OutsideTripleExceptionPin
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
import Uniform2754OrdinaryHistoryCarrier
import Uniform2754OrdinaryHistoryProbe
import Uniform2754OutsideTripleOverlapTraffic
import Uniform2754OutsideTripleDepleteWholeProbe
import Uniform2754OutsideTripleSparsePoint
import Uniform2754OutsideTripleTensorAssignment
import Uniform2754OutsideTripleHistoricalGuard
import Uniform2754OutsideTripleReturnCoarse
import Uniform2754OutsideTripleResidualGate
import Uniform2754OutsideTripleCalendar
import Uniform2754OutsideTripleTensor
import Uniform2754OutsideTripleTwoCut
import Uniform2754OutsideTripleInteriorCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
structure Sheet (n j : ℕ) where
 D : Traffic n
 T : List ℕ
 sorted : T.Pairwise (· > ·)
 pre : ∀ t∈T,t<j
 complete : ∀ t<j, t∈T ∨ ∃ i,t∈D.times i
variable {n j : ℕ} {k : Fin 3} {r : Ticket}
namespace Sheet
variable (s : Sheet n j)
end Sheet
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
