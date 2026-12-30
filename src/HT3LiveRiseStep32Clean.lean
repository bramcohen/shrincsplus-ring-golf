import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The frame 64 write history and its leading frame word leave the step word of frame 32 untouched. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem rise_step32_clean : untouched (addr 64 :: writes64) (addr 32 + 24) := by
  unfold untouched writes64
  decide +kernel

#print axioms rise_step32_clean
end Alias29.U2752.HT3.Launch.Group
