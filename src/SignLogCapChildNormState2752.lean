import SignLogCapChildEntryPrepared2752

/-! See docs/reduction/SignLogCapChildNormalized2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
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

open Alias29.U2752.LogCap.OwnerStart (Start)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (cacheAtSeek)
open Attached.Route (height)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)

variable {z tr : MachineState} {mark : Mark} {fs : History Place} {p : Place}

open Alias29.U2752.LogCap.OwnerStart (Installation)
open Alias29.U2752.SignerLog.Scan.TargetStages (SearchStart)
theorem normRunning (seek0 : SearchStart (height p) s t) (inst : Installation (height p) t)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel) :
    t.pc = (height p).seek ∧ t.getReg .x4 = framePtr 1 ∧ t.getReg .x3 = 0x100000 ∧
    Running (height p) g t lists v (fun _ => True) t (fun _ => 0) ∧
    (Successful (height p) g t (t.getMem 4320) lists v → Signer.OwnerMenu.Choices t →
        Inputs (height p) g t lists v) := by
  obtain ⟨w,pc,stack,_,pos,tree,run⟩ := inst
  have d := searchDepth seek0
  have seek := seek0.ready
  exact ⟨tree.seek.pc,tree.seek.node,tree.seek.ctrl,
    ⟨tree.frames pc run,fun _ lo hi _ => tree.paused lo hi,
      tree.childReady stack pos,fun _ _ => rfl,cacheAtSeek seek d g,
      tree.seek.root,tree.seek.pass,tree.seek.twin⟩,
    fun ok c => ⟨ok,c,d,seek.parameters.table,seek.parameters.digits⟩⟩

theorem normModel {Q V : Type} [DecidableEq Q] {tree : Nat → TreeModel Q RowLabel}
    {answers : Q → Alias29.Shortage.Ans} (seek0 : SearchStart (height p) s t) (inst : Installation (height p) t)
    (model : RowModel (height p) g t (t.getMem 4320) tree answers)
    (M : RootModel Q V 0) (good : (M.rootOf answers).Good 0)
    (left : (tree 2).evalPhys answers = (M.left.evalPhys answers).map (List.map M.toLabel))
    (right : (tree 3).evalPhys answers = (M.right.evalPhys answers).map (List.map M.toLabel))
    (choices : Signer.OwnerMenu.Choices t) :
    ∃ rows vals, Running (height p) g t rows vals (fun _ => True) t (fun _ => 0) ∧
      Inputs (height p) g t rows vals ∧
      (∀ xs, M.left.evalPhys answers = some xs → rows 2 = xs.map M.toLabel) ∧
      (∀ ys, M.right.evalPhys answers = some ys → rows 3 = ys.map M.toLabel) := by
  obtain ⟨ls,rs,l,r,bl,br,ok⟩ := model.ofRoot M good left right
  obtain ⟨_,_,_,run,inputs⟩ := normRunning (g := g) seek0 inst (physicalLists tree answers)
    (labelsOf (physicalLists tree answers))
  refine ⟨_,_,run,inputs ok choices,?_,?_⟩
  · intro xs eq
    have := Option.some.inj (eq.symm.trans l)
    rw [this,bl]
  · intro ys eq
    have := Option.some.inj (eq.symm.trans r)
    rw [this,br]

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
