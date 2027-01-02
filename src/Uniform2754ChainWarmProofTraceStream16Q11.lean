import Uniform2754ChainWarmProofTraceStream16Q11S5
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "+Wc:9qqo4;tXAZLspVw8~$%]$_$%Dk6>u]96[G*u3~%]'cl*.Pi[,#NPE$N3'~$/Q;pYh^N]tZASuD%Y~7z3`Ih[/QNi1>Uw2~%>rZ0w(sK6;v:lV~0:QTrYvfEPKEt~~~~~"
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
