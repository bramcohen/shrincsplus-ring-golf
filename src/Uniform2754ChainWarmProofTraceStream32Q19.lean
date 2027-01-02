import Uniform2754ChainWarmProofTraceStream32Q19S5
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "?b#+^yuA<9N|=NUqjJ?J~''TKH2>*.h[AU('KpYge~0&dZrT)gz#nUpF*U%&|~+nQ>zFH20JKe&p06]w~&>|7g^>7;bRxe5eR<~jMT'RjT4U_F[7qG~,WV@|(;Qv,yDkc~~~~~~~~~~~~~"
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 20).map (gross (eligible (s.state 6)) 19) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 20).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
