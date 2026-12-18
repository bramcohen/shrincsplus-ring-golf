import Uniform2754OutsideTripleOwnerKeepTotal
import Uniform2754OutsideTripleOwnerObstruction
import Uniform2754OutsideTripleOwnerTotal
import Uniform2754OutsideTripleEdgeGuarded
import Uniform2754OutsideTripleOverlapMarkerLocal
import Uniform2754OutsideTripleActual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch Repair
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 23000

/-- Separate the retained calculations from the three outstanding prices.
The late edge excludes j=0, already paid by Edge.edgeBound. -/
theorem outsideFromPrices {O R L : ℚ}
    (ord : totalOrdered * 10^6 ≤ O)
    (res : (totalResidual - outsideEdge) * 10^6 ≤ R)
    (late : Edge.late * 10^6 ≤ L) :
    (∑ j∈outsideFour,outsideDelta j) ≤ O+R+L+9199/1000-223761/100-rebate := by
  rw [residualSplit] at res
  rw [signedOutside]
  linarith only [ord,res,late,Edge.edgeBound]

/-- The directed stress-test allocation, conditional on actual occurrence comparisons. -/
theorem outsideProjection
    (ord : totalOrdered * 10^6 ≤ 1349639079841/10^9)
    (res : (totalResidual - outsideEdge) * 10^6 ≤ 231916170771/10^9)
    (late : Edge.late * 10^6 ≤ 910307123395/10^9) :
    (∑ j∈outsideFour,outsideDelta j) ≤ 263451374007/10^9 - rebate := by
  exact (outsideFromPrices ord res late).trans (by norm_num)

theorem outsidePool {O R L : ℚ}
    (ord : totalOrdered * 10^6 ≤ O)
    (res : (totalResidual - outsideEdge) * 10^6 ≤ R)
    (late : Edge.late * 10^6 ≤ L)
    (pool : O+R+L ≤ 3052411/1000 + rebate) :
    (∑ j∈outsideFour,outsideDelta j) ≤ 824 := by
  linarith only [outsideFromPrices ord res late,pool]

#print axioms Interior.Keep.orderedTotal
#print axioms Interior.Keep.residualTotal
#print axioms Interior.Keep.signed
#print axioms Interior.Contracted.excessive
#print axioms Interior.Traffic.markerLocal
#print axioms Edge.guardedSeven
#print axioms actualOutsideCeiling
#print axioms outsideProjection
#print axioms outsidePool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
