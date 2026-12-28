import HT3LaunchGroupFour2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The child word of frame 130, at the frame plus 16, is untouched by the pair writes of frame 261 over the middle writes of the upper writes at frame 130. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem join130_node_clean :
    untouched (pairWrites 261 ++ middle upperWrites 130) (addr 130 + 16) := by
  unfold untouched
  decide +kernel

#print axioms join130_node_clean
end Alias29.U2752.HT3.Launch.Group
