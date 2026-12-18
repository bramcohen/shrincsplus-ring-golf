import Uniform2754ChainWarmProofTraceStream64Q15S5
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [22810860686880003146083438116101852463,3048165809487165219487592578543085655,94901443261788620368516989758398712,625271042344792236027482659059285,2022699683767619054745230625701,3623374577883757681930340886,0,0,0,0,0,0,0,0,0,0]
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
