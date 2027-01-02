import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream16Q10S5
namespace WarmCore.Intake.Light.Stream.Stream16Q10
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "(U|[shSOdMwQO@E;y7,i~^XZErbNhX;FU|X.WRD[~$Zi8PYv@x:8@+7N{QDe~[hYe=v4(]bwZn:C]k~,j9Ow@92nF=fj]*U~{W91<S?DSO?]bP~&q)SdO*m1|S&H~~~~"
def wild : List Nat := eval% b90List "$cQaiC,l],J`'Q~$:[V^[i0'6$[TL~]BOUt'^j7rL?5~YGko&is:L^JP@~D&@X7SP[2Tl,'~/Rp&UOm)so,?|~$OhUl'<I4Jhy7~6Z)R1.&|b^k~M+9}m`dra~%^[55eme~$v>[[e2"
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
