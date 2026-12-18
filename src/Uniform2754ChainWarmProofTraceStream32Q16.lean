import Uniform2754ChainWarmProofTraceStream32Q16S5
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [124117603203272585298615540988882719712,16992938379004878148059702402228124261,538967815894968830771074314469003905,3779240966295081817081151780474437,13165588568315656329316602400721,28377293728450897097422234796,34467473492570560109178827,0,0,0,0,0,0,0,0,0,0]
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 17).map (gross (eligible (s.state 6)) 16) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 17).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
