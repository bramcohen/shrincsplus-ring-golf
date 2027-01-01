import Top2752ScanFinished
import Top2752RootLayout

/-! Statement and proofs; built by the lead before landing.

Once every frame above the root is finished, the root search layout holds. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem finished_layout {s : MachineState} {H : Heap} (frame : s.getReg .x4 = addr 1)
    (st : Static s 1) (fin : FinishedFrames s H 1) : RootSearch.Layout s H :=
  RootSearch.layout (H := H) frame st (fin 2 (by decide) (by decide)).kid (fin 3 (by decide) (by decide)).kid

#print axioms finished_layout
end Alias29.U2752.Top.Mem
