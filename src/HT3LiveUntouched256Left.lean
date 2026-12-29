import HT3LaunchRefillCompare2752

/-! Statement and proofs; built by the lead before landing.

The left word of frame 256 is untouched by the refilled writes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem untouched_refilled_256_16 : untouched refilledWrites (Frames.addr 256 + 16) := by
  unfold untouched refilledWrites
  decide

#print axioms untouched_refilled_256_16
end Alias29.U2752.HT3.Launch.Group
