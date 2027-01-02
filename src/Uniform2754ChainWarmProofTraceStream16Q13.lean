import Uniform2754ChainWarmProofTraceStream16Q13S5
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "29B3'v^$&v6|H')[oMvP~$x;lVw+G_oXrKHwipHyL~(6j.J+Jn,($L8Br3X@X~%b2VCKCBO]L2JQm^mg~_hG`51dHsyr8FcXe~+q#tK'd5F4oA=fL~hzcBs+-VtU)oS~~~~~~~"
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 14).map (gross (eligible (s.state 6)) 13) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 14).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
