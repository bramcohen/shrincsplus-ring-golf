import Uniform2754OutsideTripleOwnerAudit
import Uniform2754OutsideTripleEdgePriorityBook
import Uniform2754OutsideTripleOverlapObstacle
import Uniform2754OutsideTripleOverlapActivePaid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch Repair
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000

/-- Allow a single joint comparison with the model, in unscaled millionths.
The fixed j=0 charge is added back by the proof. -/
theorem outsideJoint {extra : ℚ}
    (joint : (totalOrdered + (totalResidual - outsideEdge) + Edge.late) * 10^6
      ≤ 2491862374007/10^9 + extra) :
    (∑ j∈outsideFour,outsideDelta j) ≤ 263451374007/10^9 + extra - rebate := by
  rw [residualSplit] at joint
  rw [signedOutside]
  linarith only [joint, Edge.edgeBound]

theorem outsideJointRoom {extra : ℚ}
    (joint : (totalOrdered + (totalResidual - outsideEdge) + Edge.late) * 10^6
      ≤ 2491862374007/10^9 + extra)
    (room : extra ≤ 560548625993/10^9 + rebate) :
    (∑ j∈outsideFour,outsideDelta j) ≤ 824 := by
  linarith only [outsideJoint joint,room]

#print axioms Edge.Visits.fixedPinCost
#print axioms Interior.Traffic.Obstacle.obstruction
#print axioms Interior.Traffic.Active.activeObstruction
#print axioms Interior.Traffic.Active.witness
#print axioms Interior.Keep.room
#print axioms outsideProjection
#print axioms outsideJointRoom
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
