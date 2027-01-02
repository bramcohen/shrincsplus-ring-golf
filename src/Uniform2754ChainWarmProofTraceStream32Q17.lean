import Uniform2754ChainWarmProofTraceStream32Q17S5
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "/Q4:QoDfjL09aU:-<sAH~$gjbvUAO}oWl3)kztUqp~(+O8FE<N9l}S8j3+>&9~&GJTedKW2tz7q#5*$b~$/iQY;8C`VuGR`0sT~8OPmdnf,lpNr6Pv~%O#I;Xi*%]M[Fh~~~~~~~~~~~"
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 18).map (gross (eligible (s.state 6)) 17) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 18).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
