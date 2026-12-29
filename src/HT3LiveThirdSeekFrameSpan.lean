import HT3LaunchThird2752

/-! Statement and proofs; built by the lead before landing.

At the third tip the frame register spans a 64-byte aligned frame. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem ThirdSeek.frame_span {m : Mode} {h : Hash} {s v : MachineState}
    (a : ThirdSeek m h s v) : TopSeek.Span (v.getReg .x4) 64 := by
  rw [a.frame]
  unfold TopSeek.Span
  decide +kernel

#print axioms ThirdSeek.frame_span
end Alias29.U2752.HT3.Launch
