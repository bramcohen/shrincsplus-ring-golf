import SignLogMenuSeek2752
import SignLogCapMenuScope2752
import SignLogCapChildProgress2752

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
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_zero le_disc_emitHalfStep)
variable {lists : Nat → List RowLabel}

open Alias29.U2752.SignerLog.Scan.TargetStages (SelectedMenu SearchStart search_start)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (cacheAtSeek)

variable {u : MachineState}

theorem searchDepth (a : SearchStart h s t) : t.getMem 4376 = h.value := by
  obtain ⟨v,⟨_,_,sel⟩,out⟩ := a.tree
  obtain ⟨w,tree,_,_,_,_,mem⟩ := out.tree
  exact (tree.frame 4376 (by unfold OutsideTree; decide) (by unfold Beyond; decide)).trans
    ((mem 4376 (by decide)).trans sel.depth)

theorem searchRunning (g : Hash) (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel)
    (par : Menu.Parameters s) (sel : SelectedMenu h s u) :
    ∃ t, Steps SignerLog.image u (h.total+390) (h.total+390) t ∧
      SearchStart h s t ∧ t.pc = h.seek ∧ t.getReg .x4 = framePtr 1 ∧
      t.getReg .x3 = 0x100000 ∧ Running h g t lists v (fun _ => True) t (fun _ => 0) ∧
      (Successful h g t (t.getMem 4320) lists v → Signer.OwnerMenu.Choices t →
        Inputs h g t lists v) := by
  have original := sel
  obtain ⟨_,_,start⟩ := sel
  obtain ⟨t,run,out,w,pc,steps,tree,stack,pos⟩ :=
    dispatchInstalled start.pc start.stack start.depth
  have a := search_start par original out
  have depth := searchDepth a
  have ready := tree.childReady stack pos
  refine ⟨t,run,a,tree.seek.pc,tree.seek.node,tree.seek.ctrl,?_,?_⟩
  · exact ⟨tree.frames pc steps,fun _ lo hi _ => tree.paused lo hi,
      ready,fun _ _ => rfl,cacheAtSeek a.ready depth g,tree.seek.root,tree.seek.pass,tree.seek.twin⟩
  · exact fun inputs choices =>
      ⟨inputs,choices,depth,a.ready.parameters.table,a.ready.parameters.digits⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
