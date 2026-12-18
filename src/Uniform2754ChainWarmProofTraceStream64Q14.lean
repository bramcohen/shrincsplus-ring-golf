import Uniform2754ChainWarmProofTraceStream64Q14S5
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [16323837419995973757242661360689620711,2127089370981579848064162630438491477,64968171307988743060016140753728446,400178666546649376751275682894097,1195283502671283943826467495983,1985962980507204352790167158,0,0,0,0,0,0,0,0,0]
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 15).map (gross (eligible (s.state 6)) 14) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 15).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
