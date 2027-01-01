import SignLogCapChildInstalledStart2752
import SignLogCapChildOwnerInitial2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (cacheAtSeek initial)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem _root_.Ready2752.IsolatedRunning.checked
  {d : Height} {S b : MachineState}
    {g : Hash} {lists : Nat → List RowLabel} {v : Nat → Nat → RowLabel}
    (a : Alias29.U2752.SignerLog.Scan.TargetStages.SearchStart d S b)
    (inst : Alias29.U2752.LogCap.OwnerStart.Installation d b)
    (ok : Successful d g b (b.getMem 4320) lists v)
    (choices : Signer.OwnerMenu.Choices b)
    (l : OwnerOffer.Tree) (p : Place) :
    OwnerState d g l p lists v 0 b (initial d.value.toNat).phi := by
  obtain ⟨w, pc, stack, _, pos, tree, run⟩ := inst
  have depth := searchDepth a
  have seek := a.ready
  have init : Running d g b lists v (fun _ => True) b (fun _ => 0) :=
    ⟨tree.frames pc run, fun _ lo hi _ => tree.paused lo hi,
     tree.childReady stack pos, fun _ _ => rfl, cacheAtSeek seek depth g,
     tree.seek.root, tree.seek.pass, tree.seek.twin⟩
  have inputs : Inputs d g b lists v :=
    ⟨ok, choices, depth, seek.parameters.table, seek.parameters.digits⟩
  exact tree.initialState init inputs l p

#print axioms _root_.Ready2752.IsolatedRunning.checked
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
