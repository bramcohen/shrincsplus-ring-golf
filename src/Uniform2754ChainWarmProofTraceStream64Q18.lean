import Uniform2754ChainWarmProofTraceStream64Q18S5
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [57270424413772129517011592895600781462,8202153815980072330671361493511094583,269384320188628743123489898510124683,2109777131942049998418185046400559,8360001481470598946033564081707,18733832923004380448530264810,0,0,0,0,0,0,0,0,0,0,0,0,0]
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
