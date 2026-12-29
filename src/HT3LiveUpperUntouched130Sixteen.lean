import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The upper write history leaves the word at frame 130 plus 16 untouched. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem upper_untouched_130_16 : untouched upperWrites (addr 130 + 16) := by
  unfold untouched upperWrites writes64
  decide +kernel

#print axioms upper_untouched_130_16
end Alias29.U2752.HT3.Launch.Group
