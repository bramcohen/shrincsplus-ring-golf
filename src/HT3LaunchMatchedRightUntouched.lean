import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The header word of frame 521 is untouched by the right-hand writes of the upper history at frame 260. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem untouched_right_header_521 :
    untouched (rightWrites upperWrites 260) (Frames.addr 521 + 32) := by
  unfold untouched rightWrites across upperWrites writes64
  decide +kernel

#print axioms untouched_right_header_521
end Alias29.U2752.HT3.Launch.Group
