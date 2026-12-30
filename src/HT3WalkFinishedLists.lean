import HT3WalkListsOfNodes
import Top2752ScanFinished

/-! Statement and proofs; built by the lead before landing.

Once every frame above the root is finished, the lists of all nonroot frames are aligned, above the scratch floor and inside memory. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem lists_of_finished {s : MachineState} {H : Alias29.U2752.Top.Heap}
    (fin : Alias29.U2752.Top.Mem.FinishedFrames s H 1) : Lists s := by
  apply lists_of_nodes
  intro j lo hi
  have k := (fin j (by omega) hi).kid
  exact ⟨(H j).es, _, _, k.node, k.node.bound.trans k.cap⟩

#print axioms lists_of_finished
end Alias29.U2752.SignerLog.HT3Walk
