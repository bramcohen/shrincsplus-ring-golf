import HT3LaunchThird2752

/-! Statement and proofs; built by the lead before landing.

At the third tip the frame register differs from the root register, so the seek is not at the root. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem ThirdSeek.root_false {m : Mode} {h : Hash} {s v : MachineState}
    (a : ThirdSeek m h s v) : TopSeek.root v = false := by
  unfold TopSeek.root
  rw [a.frame, a.ref]
  decide +kernel

#print axioms ThirdSeek.root_false
end Alias29.U2752.HT3.Launch
