import SignLogCapOwnerClose2752
import SignPathGaps
import SignLogCapChildInstalledStart2752
import SignLogCapChildRootHit2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed endAt)
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen decoded)
open OwnerMatched (request)

open Lazy (ScanData ScanSuffix count AtRow siteHeight Batch sameTag SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)

variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep TreeModel RootModel lowBits)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_zero le_disc_emitHalfStep)
variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogCap.OwnerStart (Source Start)
open Attached.Route (height owner_cursor)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)

variable {z tr : MachineState} {mark : Mark} {fs : History Place} {p : Place}

theorem sourceFields (src : Source z tr g mark fs i j p s)
    (a : Start z tr g mark fs i j p s t) :
    t.getMem 0x1908 = HT3.dst (PathWire.ownerStart (PathWire.profile p)) ∧
    t.getMem 4376 = (height p).value ∧ PathData.Table t := by
  obtain ⟨_,_,_,_,_,_,_,ring,_⟩ := src
  have r := a.search.ready
  refine ⟨?_,(r.fields 4376 (by decide) (by decide)).trans ring.height,?_⟩
  · rw [r.saved _ (by decide) (by decide) (by decide),ring.cursor,owner_cursor]
  · exact ring.table.transfer fun x lo _ => r.retry x (.inr (by omega))

theorem sourceModel {Q V : Type} [DecidableEq Q] {tree : Nat → TreeModel Q RowLabel}
    {answers : Q → Alias29.Shortage.Ans}
    (src : Source z tr g mark fs i j p s) (a : Start z tr g mark fs i j p s t)
    (model : RowModel (height p) g t (t.getMem 4320) tree answers)
    (M : RootModel Q V 0) (good : (M.rootOf answers).Good 0)
    (left : (tree 2).evalPhys answers = (M.left.evalPhys answers).map (List.map M.toLabel))
    (right : (tree 3).evalPhys answers = (M.right.evalPhys answers).map (List.map M.toLabel))
    (choices : Signer.OwnerMenu.Choices t) :
    t.pc = (height p).seek ∧ t.getReg .x4 = framePtr 1 ∧ t.getReg .x3 = 0x100000 ∧
    t.getMem 0x1908 = HT3.dst (PathWire.ownerStart (PathWire.profile p)) ∧
    t.getMem 4376 = (height p).value ∧ PathData.Table t ∧
    ∃ rows vals, Running (height p) g t rows vals (fun _ => True) t (fun _ => 0) ∧
      Inputs (height p) g t rows vals ∧
      (∀ xs, M.left.evalPhys answers = some xs → rows 2 = xs.map M.toLabel) ∧
      (∀ ys, M.right.evalPhys answers = some ys → rows 3 = ys.map M.toLabel) := by
  obtain ⟨cursor,depth,table⟩ := sourceFields src a
  obtain ⟨_,_,_,_,_,ready,_⟩ := a.installed
  exact ⟨ready.seek.pc,ready.seek.node,ready.seek.ctrl,cursor,depth,table,
    startModel a model M good left right choices⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
