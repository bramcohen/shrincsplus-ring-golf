import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream16Q10S5
namespace WarmCore.Intake.Light.Stream.Stream16Q10
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "'OlQ4W-YFYT^I(M0$M]{~R+tx/#0bJcPY|Xf-ag'~$?tXpq8$vH84Tg?/4y;~Q[o<@yR8=bpsUdNGV~+;7@F-V)jF<z_xsV~nrEuJ](FI0N$zw~&DFZ|pCh>VBO>~~~~"
def wild : List Nat := eval% b90List "$MP.u26E<+[{K=~$*ZY/T/0BppLK5~T;T1j}UGsM0jZ~Qc-_Uc19-,_^-~?$U&BC]im>-i|~-*5)VqbGhtQi%~$>GKq#dG7hv&-~3]]MDy:C_2*~HW,8{:.b<~%KAjc3Y[~$k'/eWp"
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 11).map (gross (eligible (s.state 6)) 10) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 11).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
