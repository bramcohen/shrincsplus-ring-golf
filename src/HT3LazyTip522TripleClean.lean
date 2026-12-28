import HT3LaunchGroupFour2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The triple word of frame 522, at the frame plus 40, is untouched by the middle writes of the upper writes at frame 130. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem tip522_triple_clean :
    untouched (middle upperWrites 130) (addr 522 + 40) := by
  unfold untouched
  decide +kernel

#print axioms tip522_triple_clean
end Alias29.U2752.HT3.Launch.Group
