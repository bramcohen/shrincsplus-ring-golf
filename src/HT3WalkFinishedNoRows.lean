import HT3WalkFinishedLayout
import HT3WalkRecoveryNoRows

/-! Statement and proofs; built by the lead before landing.

With every frame above the root finished and a missed recovery pass, the prepared machine state has no matching rows. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem finished_no_rows {h : Hash} {T : List (FieldTree.Node × FieldTree.Node × FieldTree.Node)}
    {x : Half} {H : Heap} {s : MachineState} (x4 : s.getReg .x4 = addr 1) (st : Static s 1)
    (fin : FinishedFrames s H 1)
    (hH : evalWithAnswerFn h (batchDown T 822
      (flatten rootShapes.2 x.r (flatten rootShapes.1 x.l fun _ => emptyNode))) = H)
    (miss : evalWithAnswerFn h (recover T x) = none) :
    TopCombine.NoRows (TopBatch.prepared s) (H 2).use.length (H 3).use.length :=
  recovery_no_rows hH (finished_layout x4 st fin).aligned miss

#print axioms finished_no_rows
end Alias29.U2752.Top.Mem
