import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream32Q10S5
namespace WarmCore.Intake.Light.Stream.Stream32Q10
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "$9R3rgD5OkA:{pjZK61k~0pwgP[t8T+#tw8JloCS~D)q+mM/#BQo7eP<ey5~0JI'hdm1aS3xpfgE{~%3qk%yuvytyfc9YU~7+lGFzC3caR5S}~~~~~"
def wild : List Nat := eval% b90List "%_G,9LJlNksx*0~%oO7UO9.CocM(E~$eyuig9+hR2EeI~$*EWBR?W<X17s.~kw.%DYS;]k*TF~6#C3Ju8'F<7(H~$4p*LEtnuqs0k~'0,;jUcXMVn~,/L}&Y3>4~XQ(lG^J~I|Z>|m"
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
