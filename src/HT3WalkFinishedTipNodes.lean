import Top2752ScanFinished

/-! Statement and proofs; built by the lead before landing.

When every frame above the root is finished, each tip frame is a node of its list with the tip link function and a capacity of at most five. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem finished_tip_nodes {s : MachineState} {H : Heap} (fin : FinishedFrames s H 1) :
    ∀ j, 412 ≤ j → j < 824 →
      Node s j (H j).es tipLR (if 412 ≤ j then 5 else 2 * capacity j) ∧
        (if 412 ≤ j then 5 else 2 * capacity j) ≤ 5 := by
  intro j lo hi
  have k := (fin j (by omega) hi).kid
  simp only [if_pos lo] at k ⊢
  exact ⟨k.node, le_rfl⟩

#print axioms finished_tip_nodes
end Alias29.U2752.Top.Mem
