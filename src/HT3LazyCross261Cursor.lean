import HT3LaunchGroupFour2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The cursor word of frame 261, at the frame plus 24, is untouched by the frame 522 store and the middle writes of the upper writes at frame 130. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem cross261_cursor :
    untouched (addr 522 :: middle upperWrites 130) (addr 261 + 24) := by
  unfold untouched
  decide +kernel

#print axioms cross261_cursor
end Alias29.U2752.HT3.Launch.Group
