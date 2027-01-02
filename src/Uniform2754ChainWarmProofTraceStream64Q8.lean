import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream64Q8S5
namespace WarmCore.Intake.Light.Stream.Stream64Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List ",5yj73'9h7hs([g#t4N~$#-2(E'SW(*[yW}mb|A~%G:7Fo{wuUbs*,x$4O~eli'Q3nqo.>zFr06~+H=Xu8iI7F#C-<I~~~~"
def wild : List Nat := eval% b90List "ux8ciEogGXaTrh~Y$C>eeC%m%.l/Z~V?(ao%C6x{jGs4~@lj}#.[uI#$720~*Ncl1mchPckU2h~W*78B_7}a|-`6~${='5W|,00w=~&SZItO%=M;~%^0+3ZVH"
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
