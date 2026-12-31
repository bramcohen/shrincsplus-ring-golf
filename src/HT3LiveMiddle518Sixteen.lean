import HT3LaunchGroup1292752

/-! Statement and proofs; built by the lead before landing.

The middle write history over the frame 516 changes at frame 129 leaves the word at frame 518 plus 16 untouched. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem middle518_untouched_16 : untouched (middle changes516 129) (addr 518 + 16) := by
  unfold untouched
  decide +kernel

#print axioms middle518_untouched_16
end Alias29.U2752.HT3.Launch.Group
