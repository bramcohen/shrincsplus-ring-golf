import Uniform2754ChainWarmProofTraceStream32Q16S5
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "/D0r;`Ng4*e1N%8/I/X&~$UJjoou%IK(tcr,3OrX/~'FjL2fib*E<|p+?]:RQ~%frfGJ&c_H&,Mt,./%~pZLt{t32CPM$J%gL~2Pw>'+#>#fp@,ZE~$VTxCI#&_iiw}6~~~~~~~~~~"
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
