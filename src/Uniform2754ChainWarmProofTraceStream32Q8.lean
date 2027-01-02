import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream32Q8S5
namespace WarmCore.Intake.Light.Stream.Stream32Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "EvJsWsnR@9?;EO;1Bu#~&kcAGf<J,s+E$9`(uK)~,-3Gi]Y)Ida<TEmo1a~%idm3bq$4?LUoivB'~C9a9k@f]v5eIkGm~%+JL2?xv>1V.%3~~~"
def wild : List Nat := eval% b90List "$1TDREcNzBe]Nn~$h7gPh;f*ck#Y&~$]tLNzn^=L.wA]~yDkF]ZlL'7n;:~^QF`7>0u:x[Ut~,D,B[>SITf+9S~*N]Y7'=1c=0j~0K&[O*&V5c~,{KCQ8CN"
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
