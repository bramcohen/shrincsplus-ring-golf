import Uniform2754ChainWarmProofTraceStream64Q19S5
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [76047001477442374322996921276272053919,11125688758310424771377972970641694904,371543437549659784674556693726652651,3059008102661799762138308345900878,12846977705143849736440775509983,30360183498551531962790318850,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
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
