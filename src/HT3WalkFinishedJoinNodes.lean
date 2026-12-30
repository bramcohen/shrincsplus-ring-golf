import Top2752ScanFinished

/-! Statement and proofs; built by the lead before landing.

When every frame above the root is finished, each join frame below 412 is a node of its list with the join link function. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem finished_join_nodes {s : MachineState} {H : Heap} (fin : FinishedFrames s H 1) :
    ∀ j, 2 ≤ j → j < 412 →
      Node s j (H j).es (joinLR j) (if 412 ≤ j then 5 else 2 * capacity j) := by
  intro j lo hi
  have k := (fin j (by omega) (by omega)).kid
  simp only [if_neg (Nat.not_le_of_lt hi)] at k ⊢
  exact k.node

#print axioms finished_join_nodes
end Alias29.U2752.Top.Mem
