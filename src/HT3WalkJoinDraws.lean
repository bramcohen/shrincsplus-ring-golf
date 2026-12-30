import Top2752ScanJoinBatch

/-! Statement and proofs; built by the lead before landing.

A descending join frame has drawn at most as many answers as its two finished children hold. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem join_draws {A H : Heap} {j : Nat} {s : MachineState} (lo : 2 ≤ j) (hj : j < 412)
    (d : Descending s A H j) (fin : FinishedFrames s H j) :
    (H j).s ≤ (chOf H j).X.length + (chOf H j).Y.length := by
  have f2 := fin (2 * j) (by omega) (by omega)
  have f3 := fin (2 * j + 1) (by omega) (by omega)
  rw [chOf_X H j f2.done_le, chOf_Y H j f3.done_le]
  exact (d.join lo hj).2.2

#print axioms join_draws
end Alias29.U2752.Top.Mem
