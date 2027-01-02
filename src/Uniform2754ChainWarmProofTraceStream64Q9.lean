import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream64Q9S5
namespace WarmCore.Intake.Light.Stream.Stream64Q9
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "1|B]9G,lSqFL.n*v2U6~$ag,yZR5T;/(*9lFWO)~'0c[(zjuMpp][LSWf=~$K<l^c53X:%n/ilg;~6n/gSu-x9n;M:$#~~~~~"
def wild : List Nat := eval% b90List "d;x}t[&W+|#r>K~Zg/'5cS5s}`n/9~UngQwqP'RPyN9C~=UcD/w]/`,0_mh~0`?kNEE+:lTns(~$aq05=04hiG'Ow~*Y{4G^('(Yo1~7G2fHAE@R>~A9nnTy.Q~6Q[%s0"
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 10).map (gross (eligible (s.state 6)) 9) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 10).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
