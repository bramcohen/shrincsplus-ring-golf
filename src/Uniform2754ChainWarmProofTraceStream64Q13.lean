import Uniform2754ChainWarmProofTraceStream64Q13S5
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [11486927227695774406043670700852633126,1457855158426367654646136734629596734,43648087511796973214599333982699900,249767102741808060091163352815661,683571315561691627668722536107,952304845513074762509394784,0,0,0,0,0,0,0,0]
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
