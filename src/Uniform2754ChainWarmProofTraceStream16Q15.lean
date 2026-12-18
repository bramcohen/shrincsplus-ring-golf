import Uniform2754ChainWarmProofTraceStream16Q15S5
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [416223487016001993607304517823015252775,55650616608728675162767350675341261195,1733246014662495990429701743617629406,11429749783138097550987232279525883,37037597616086261282404506421896,73711811589504812136341610673,91688098483943251365556112,0,0,0,0,0,0,0,0,0]
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 16).map (gross (eligible (s.state 6)) 15) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 16).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
