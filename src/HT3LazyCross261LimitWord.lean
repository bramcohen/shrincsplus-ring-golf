import HT3LaunchGroupFour2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The limit word of frame 261, at the frame plus 8, is untouched by the right tip writes over the middle writes of frame 130 at frame 261. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem cross261_limit_clean :
    untouched (rightWrites (middle upperWrites 130) 261) (addr 261 + 8) := by
  unfold untouched
  decide +kernel

#print axioms cross261_limit_clean
end Alias29.U2752.HT3.Launch.Group
