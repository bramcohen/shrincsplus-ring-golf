import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream16Q8S5
namespace WarmCore.Intake.Light.Stream.Stream16Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "%+lRti%XN|6zkT,i49A>~8@c5VPsfau^Y&|'j#a8~T:Ga8_>;`jYwVCb3v2~2T.ScBQgik*&G8Nyj~$qM8aGdX=)Axqj_^~/)<2hm[WVvmvqD~~~"
def wild : List Nat := eval% b90List "2Pk(y^>2gX<J|~3Px1/N8w8@0HM~1%TCW_|`FO}bM~Q8XJ>$3+>DX.T~9ilNxy;`tsAY=~*jCp<i%yZp`]k~I4}vm=N@/.K%~fF)cr4l=>J~SLHP<qqT"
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
