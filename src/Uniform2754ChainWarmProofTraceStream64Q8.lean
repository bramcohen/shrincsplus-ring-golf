import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream64Q8S5
namespace WarmCore.Intake.Light.Stream.Stream64Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "/;CkFuCpxg]z5hgn(^G~$7zeQmpIwdW+:WnB#e'~%uXTL3jqJoChQIPf#x~rm]_}W(k`5eHV]|[~,oa{@%Z/[;QDf+T~~~~"
def wild : List Nat := eval% b90List "$(g@|m0BT}Pr[nJ~cLslel,}YG)'L_~`AaWMMEl8|K`%;~FMeWXdN(Lt^K>V~+_EGF]yac`X/C&~`U6yk)r=TJ+c&~%8:%l`^m@gre~&vH;fqf81)~%q_U{OSc"
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 9).map (gross (eligible (s.state 6)) 8) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 9).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
