import HT3LiveFourthRoot
import HT3LiveTipNonroot

/-! Statement and proofs; built by the lead before landing.

In a fourth seek state the frame register differs from the root register. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

theorem FourthSeek.nonroot {m : Mode} {h : Hash} {s v : MachineState} {k : Nat}
    (f : FourthSeek m h s v k) : v.getReg .x4 ≠ v.getReg .x6 := by
  rw [f.frame]
  exact Group.live_tip_nonroot (j := 515) (by decide) (by decide) f.root_reg

#print axioms FourthSeek.nonroot
end Alias29.U2752.HT3.Launch
