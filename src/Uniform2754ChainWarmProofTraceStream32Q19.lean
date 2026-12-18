import Uniform2754ChainWarmProofTraceStream32Q19S5
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [302455172165656225163331629991628441524,44256672168261043971750899856519926558,1478118791008075838938895324136635641,12172822338433036543675867479525968,51187971175601913261868512779355,135905494159586923997836403459,210575486081179936482151868,0,0,0,0,0,0,0,0,0,0,0,0,0]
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
