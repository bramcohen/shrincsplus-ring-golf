import HT3LaunchGroupFour2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The limit word of frame 65, at the frame plus 8, is untouched by the pair writes of frame 261 over the middle writes of the upper writes at frame 130. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem join130_caller_clean :
    untouched (pairWrites 261 ++ middle upperWrites 130) (addr 65 + 8) := by
  unfold untouched
  decide +kernel

#print axioms join130_caller_clean
end Alias29.U2752.HT3.Launch.Group
