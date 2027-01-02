import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream16Q9S5
namespace WarmCore.Intake.Light.Stream.Stream16Q9
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "%mhx85E8I:ts=uMqP)3r~?W3=-%WKhCqYJv|Govz~jHBU9l}_gy1jS?r#ve~;W6w=GF8i?x^JZc:>~&iY)V[uMSGl2ePV-~?Yu*a>+hf]/Tmb~~~~"
def wild : List Nat := eval% b90List "YAnc+y.tiLUK8~nY}Sjd*1'Pi]:~PVKh%>AUt|Do-~C.0BiA_2j#Y4d~82.#dNViAuyj[~-'2@&[}9FpW(/~$Jccp8KzVJK6v~&quJ's#cIhR~(c{yYPav*~&X:It>I"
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
