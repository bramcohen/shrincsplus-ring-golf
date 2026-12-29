import HT3LiveRowNonroot
import HT3LaunchLeftCompare2752

/-! Statement and proofs; built by the lead before landing.

After the compare of the left partner at frame 128, the node frame register differs from the root register. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LeftCompared.nonroot128 {m : Mode} {u w : MachineState} {d r : Word}
    (c : LeftCompared m u w 128 d r) (root : w.getReg .x6 = 0x92040) :
    w.getReg .x4 ≠ w.getReg .x6 := by
  rw [c.frame]
  exact live_row_nonroot (j := 128) (by decide) (by decide) root

#print axioms LeftCompared.nonroot128
end Alias29.U2752.HT3.Launch.Group
