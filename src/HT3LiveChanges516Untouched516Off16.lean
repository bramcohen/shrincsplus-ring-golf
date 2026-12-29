import HT3LaunchFifth2752

/-! Statement and proofs; built by the lead before landing.

The frame 516 change history leaves the word at frame 516 plus 16 untouched. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem changes516_untouched_516_16 : untouched changes516 (Frames.addr 516 + 16) := by
  unfold untouched changes516 changes64 changes128
  decide +kernel

#print axioms changes516_untouched_516_16
end Alias29.U2752.HT3.Launch
