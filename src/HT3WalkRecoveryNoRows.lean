import Top2752RootFirst

/-! Statement and proofs; built by the lead before landing.

If the recovery pass finds no pair, the evaluated heap has no matching rows in the aligned machine state. -/
namespace Alias29.U2752.Top
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem recovery_no_rows {h : Hash} {T : List (Alias29.Images.FieldTree.Node × Alias29.Images.FieldTree.Node × Alias29.Images.FieldTree.Node)}
    {x : Half} {H : Heap} {u : MachineState}
    (hH : evalWithAnswerFn h (batchDown T 822
      (flatten rootShapes.2 x.r (flatten rootShapes.1 x.l fun _ => emptyNode))) = H)
    (aligned : Mem.RootSearch.Aligned u H)
    (miss : evalWithAnswerFn h (recover T x) = none) :
    TopCombine.NoRows u (H 2).use.length (H 3).use.length := by
  unfold recover at miss
  rw [evalWithAnswerFn_bind, hH, evalWithAnswerFn_pure] at miss
  exact (Mem.RootSearch.rootPick_none_iff aligned).mp miss

#print axioms recovery_no_rows
end Alias29.U2752.Top
