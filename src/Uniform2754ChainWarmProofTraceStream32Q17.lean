import Uniform2754ChainWarmProofTraceStream32Q17S5
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [169035346391379576277680796872827667637,23682763884275678732522255557835092006,764634655381802104204970344679810992,5678385298736976354664059850478852,21159929927128856218360614922459,49172625791255361067212650032,63265550679359721577644818,0,0,0,0,0,0,0,0,0,0,0]
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 18).map (gross (eligible (s.state 6)) 17) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 18).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
