import Uniform2754ChainWarmProofTraceStream16Q19S5
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [1416904008646495290919802274454617569824,207399614880343632425893241436156204588,6928454472146664806572166996908866002,57086865313268371070867869523354180,240186380161124801756948293317579,639185790910183952397646813787,1090809653821499522627905392,0,0,0,0,0,0,0,0,0,0,0,0,0]
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 20).map (gross (eligible (s.state 6)) 19) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 20).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
