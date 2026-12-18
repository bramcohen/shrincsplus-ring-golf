import Uniform2754ChainWarmProofTraceStream32Q15S5
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [89892245584549203195091908880352143202,12014387358084204077526394783674783460,374100334235577081306588875152530474,2465547292007554643585670035993690,7984582852957959196998164007855,15843649188084936351545927556,18024808378243768495384227,0,0,0,0,0,0,0,0,0]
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
