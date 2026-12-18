import Uniform2754ChainWarmProofTraceStream16Q18S5
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [1062998641368242507060664925686983868264,152320419874001908534878859232185143791,5004380874403124029188783751414747025,39224190586293638566656659069935828,155682686162911370148638094189542,388466947672948999662197404127,615638196184077200087193835,0,0,0,0,0,0,0,0,0,0,0,0]
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 19).map (gross (eligible (s.state 6)) 18) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 19).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
