import HT3LaunchRefill2752

/-! Statement and proofs; built by the lead before landing.

A refill at frame 128 has a right run start that is a 32 byte span. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Refill.drain_right_span128 {p : MachineState} (r : Refill p) :
    TopSeek.Span (TopSeek.word p (Frames.addr 257) 0) 32 := by
  rw [r.right]
  unfold TopSeek.Span
  decide +kernel

#print axioms Refill.drain_right_span128
end Alias29.U2752.HT3.Launch.Group
