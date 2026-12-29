import HT3LaunchRefillCompare2752
import HT3LiveRowNonroot

/-! Statement and proofs; built by the lead before landing.

After the compare at frame 256, the frame register differs from the root register. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Compared256.frame_nonroot {m : Mode} {h : Hash} {s z y t : MachineState} {k : Nat}
    (b : Compared256 m h s z y t k) (root : t.getReg .x6 = 0x92040) :
    t.getReg .x4 ≠ t.getReg .x6 := by
  rw [b.result.frame]
  exact live_row_nonroot (j := 256) (by decide) (by decide) root

#print axioms Compared256.frame_nonroot
end Alias29.U2752.HT3.Launch.Group
