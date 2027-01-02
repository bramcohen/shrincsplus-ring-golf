import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream16Q8S5
namespace WarmCore.Intake.Light.Stream.Stream16Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "$biDPKNDOW9'?F8?Tbou~3Zl(2Esy3tvSsQUfU$B~JuF)nkp_uC@jgP-9pB~/1IBr+-0pojB<L.yn~$VP=mr+R?8@Sr>oP~,V]YgQ26bTupzl~~~"
def wild : List Nat := eval% b90List "/aP=-'.JWNmyk~0UAY?Ug2G/l/R~.FJIQp3>R3vF5~JU$H1sxA*83Ue~6&b'oCKH@a'gH~)l<W6]]a(0%]#~Ct)nidOhilwX~_.Os=gQ}M7~NsU#]a}<"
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
