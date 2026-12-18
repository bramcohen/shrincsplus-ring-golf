import Uniform2754ChainWarmProofTraceStream64Q11S5
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [5354764757298501043648742191689515143,642051459996058685482960135325644959,18419768354427996906487212171604349,88779330146451540730596499945419,197496325024815036891363810240,195195737770354780492993951,0,0,0,0,0,0]
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 12).map (gross (eligible (s.state 6)) 11) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 12).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
