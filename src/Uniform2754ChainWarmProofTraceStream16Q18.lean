import Uniform2754ChainWarmProofTraceStream16Q18S5
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "rb4'N(4A<%%b0(/lFr3;~.;n[WaM:KdTkI6SQP,eL~DAf3D[/R?D$W4B0P0ne~:QiDZH^>%3T[*,Xbm^~+G/`Q.oXl)tBW1OsC~$slg?Cg3cESL.8Zq~;6kL%lTY?OXclZ~~~~~~~~~~~~"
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
