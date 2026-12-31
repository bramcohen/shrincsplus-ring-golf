import HT3LaunchGroupDecision2752

/-! Statement and proofs; built by the lead before landing.

The frame 64 write history leaves the word at frame 128 plus 16 untouched. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem writes64_untouched_128_16 : untouched writes64 (Frames.addr 128 + 16) := by
  unfold untouched writes64
  decide +kernel

#print axioms writes64_untouched_128_16
end Alias29.U2752.HT3.Launch.Group
