import HT3WalkRecordsOfNodes
import HT3WalkFinishedJoinNodes
import HT3WalkFinishedTipNodes

/-! Statement and proofs; built by the lead before landing.

Once every frame above the root is finished and its entries index its children, the records of all nonroot frames are aligned. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem finished_records {s : MachineState} {H : Alias29.U2752.Top.Heap}
    (fin : Alias29.U2752.Top.Mem.FinishedFrames s H 1)
    (inside : ∀ j, 2 ≤ j → j < 412 → ∀ e ∈ (H j).es,
      e.li < (H (2 * j)).es.length ∧ e.ri < (H (2 * j + 1)).es.length) : Records s :=
  records_of_nodes (fun j => (H j).es)
    (fun j => if 412 ≤ j then 5 else 2 * Alias29.U2752.HT3.Frames.capacity j)
    (Alias29.U2752.Top.Mem.finished_join_nodes fin)
    (fun j lo hi => ⟨Alias29.U2752.Top.Mem.tipLR, (Alias29.U2752.Top.Mem.finished_tip_nodes fin j lo hi).1⟩)
    inside

#print axioms finished_records
end Alias29.U2752.SignerLog.HT3Walk
