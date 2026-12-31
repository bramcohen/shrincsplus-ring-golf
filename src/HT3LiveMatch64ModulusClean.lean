import HT3LaunchGroup1292752

/-! Statement and proofs; built by the lead before landing.

The frame 129 group writes and the frame 516 changes leave the modulus word of frame 32 untouched. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem match64_modulus_clean : untouched (groupWrites 129 ++ changes516) (addr 32 + 8) := by
  unfold untouched
  decide +kernel

#print axioms match64_modulus_clean
end Alias29.U2752.HT3.Launch.Group
