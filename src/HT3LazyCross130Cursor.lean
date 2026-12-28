import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The cursor word of frame 130 is untouched by the writes of frame 260 followed by the frame 521 store
and the right tip writes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem cross130_cursor :
    untouched (parentWrites 260 ++ (addr 521 :: rightWrites upperWrites 260)) (addr 130 + 24) := by
  unfold untouched
  decide +kernel

#print axioms cross130_cursor
end Alias29.U2752.HT3.Launch.Group
