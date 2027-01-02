import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream32Q9S5
namespace WarmCore.Intake.Light.Stream.Stream32Q9
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "];3:?'ei)tteH<vJe}d~)K6&c*js5Bxp12kIaBS~2s.9s=]b^9&PU8ADO2~(SMF(nOe;7OC&#XVb~pK`T$ni6Q*K>:g}~)<3`y(AnG])LBG~~~~"
def wild : List Nat := eval% b90List "%3UPi}aW}lJh{2~%hN@_]fsD@D7WD~$&E'eTxS8:YnMW~$9c@v{p>`X&RLO~V*6W@|HkfPq6d~3?2'?x-4{nuot~@0z2>}BARWs,~r/U(+k0ips~$<CLpNb]?~lSH@6T"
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
