import Uniform2754ChainWarmProofTraceStream16Q16S5
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "Mc^30:s7;@7wN/:94RKH~(pIM]#&Y&]-jx.2rg,N:~3c(f]<(*hLI=Ry8/qWT~-T*:==b6wu:V'h22EV~&>fb|KUiHXg?60kTC~]rnwkET$P02d8f#~*,^.p{,8k]Uwd9~~~~~~~~~~"
def wild := wild6
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 17).map (gross (eligible (s.state 6)) 16) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 17).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
