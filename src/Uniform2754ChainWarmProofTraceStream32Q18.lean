import Uniform2754ChainWarmProofTraceStream32Q18S5
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine := [227379532687145520875572685729467157083,32570456035472709583459056658994804721,1069835503659219453095898616999033782,8380997965541413256856731463331532,33246054347793525006953163832113,82791708670697852120445835083,112061174388503497732928087,0,0,0,0,0,0,0,0,0,0,0,0]
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 19).map (gross (eligible (s.state 6)) 18) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 19).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
