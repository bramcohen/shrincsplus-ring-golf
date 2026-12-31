import Uniform2754OutsideTripleOverlapTraffic
import Uniform2754OutsideTripleOwnerBook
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
import Uniform2754OutsideTripleOwnerSchedule
import Uniform2754OutsideTripleInteriorMark
import Uniform2754OutsideTripleDepleteWholeProbe
import Uniform2754OutsideTripleInteriorCell
import Uniform2754OutsideTripleSparsePoint
import Uniform2754OutsideTripleTensorAssignment
import Uniform2754OutsideTripleHistoricalGuard
import Uniform2754OutsideTripleReturnCoarse
import Uniform2754OutsideTripleResidualGate
import Uniform2754OutsideTripleCalendar
import Uniform2754OutsideTripleTensor
import Uniform2754OutsideTripleTwoCut
import Uniform2754OutsideTripleInteriorNarrow
import Uniform2754OrdinaryHistoryCarrier
import Uniform2754OrdinaryHistoryProbe
import Uniform2754OutsideTripleRepairBound
import Alias29ContactsRepair
import Alias29ContactsKeys
import Alias29ContactsEnvelope
import Alias29ContactsGuardLaw
import Alias29ContactsFill
import Alias29PinPrice
import Uniform2754OrdinaryHistoryTriple
import Uniform2754OutsideTripleSharpTotal
import Uniform2754OutsideTripleResidualSplit
import Uniform2754FinalBalance21
import Alias29ContactsGuardOnly
import Alias29ContactsScale
import Uniform2754FinalOccurrence21
import Uniform2754OutsideTripleTotals
import Uniform2754OutsideTripleEdgePrice
import Uniform2754OrdinaryHistoryProbePickBandsMatrix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag
open Finset Contacts Batch
open Seam.PhysicalSum.Bands.Cohorts.ChainRim
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
abbrev Quote := Fin 44 → Rates
def served (X : Quote) (j : Fin 44) : Rates := fun k i =>
 if inRange j ∧ 4 ≤ i.val+1 then X j k i else 0
def cost (X : Quote) (i : Fin 28) : ℚ :=
 (∑ j, ∑ k, Load.commonPrice k i * served X j k i) * 10^6
theorem arrange (X : Quote) :
  (∑ j,tableCost (served X j))*10^6 = ∑ i,cost X i := by
 unfold cost tableCost
 rw [←sum_mul]
 congr 1
 rw [sum_comm (f:=fun i j => ∑ k, Load.commonPrice k i * served X j k i)]
 exact sum_congr rfl fun _ _ => sum_comm
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag
