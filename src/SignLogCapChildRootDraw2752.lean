import SignLogCapChildCounted2752
import SignLogCapChildCut2752
import SignLogCapChildCutBank2752
import SignLogCapChildPending2752
import SignLogCapReadyInsert2752
import SignLogCapRootWindow2752
import SignLogCapRootPoint2752
import SignLogOwnerExit2752
import SignLogCapChildRootHit2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Root cut and continuation". -/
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

open Alias29.U2752.LogHeads.Bucket (Site)
open Alias29.U2752.LogHeads.Bucket.Site (Point AtChild Pick ordinal ordinalFrames rootWindow)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (RootPair cutControl)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}

theorem childCaps (lo : 2 ≤ j) (hi : j < 4) :
    (childLayout h).cap j = 12250 ∧ parentMod h j = 128 := by
  rcases show j = 2 ∨ j = 3 by omega with rfl|rfl <;> cases h <;> exact ⟨rfl,rfl⟩

theorem Frames.rootLeft (a : Frames h s c v) :
    word s 0x101040 16 = 0x101080 := by
  have min : 1 < h.count := by cases h <;> decide
  exact (a.placed.cells 1 (by decide) (by omega)).inner min

theorem Running.rootDraw (run : Running h g entry lists v (fun _ => True) s c)
    (point : Point l p veto a sa (ordinal b n) s) (small : n < 12250) :
    ∃ t, Steps SignerLog.image s 13 13 t ∧ Prefix SignerLog.image g ownerStop s t 13 ∧
      t.pc = l.seek ∧ t.getReg .x4 = framePtr (if b then 2 else 3) ∧
      Running h g entry lists v (fun _ => True) t c ∧ TopSeek.Kept s t := by
  have pick : Pick (.owner l) s b n :=
    ⟨point.ctrl.node,point.ref,point.mode,by rw [TopSeek.field,point.ctrl.node]; exact run.frames.rootLeft,
      point.step,point.clear⟩
  obtain ⟨t,steps,next,ptr,_,_,_,_,_,keep,_⟩ :=
    LogHeads.FreshDraw.root_fresh_descend (rootWindow (.owner l)) point.pc (pick.rootFresh small)
  have seek : t.pc = l.seek := next.trans (by cases l <;> rfl)
  have pre := SignerLog.Scan.TargetStages.Issue.OwnerExit.stopped g steps
    (by rw [seek]; cases l <;> decide)
  obtain ⟨frames,ready,fr,cache⟩ := run.frames.kept keep run.ready run.frozen run.cache
  refine ⟨t,steps,pre,seek,ptr.trans ((ordinalFrames (.owner l) b n).1.trans ?_),
    ⟨frames,run.paused.same (fun i _ _ _ => congrFun keep.mem _),ready,fr,cache,
      (keep.regs _ (by decide)).trans run.root,(keep.regs _ (by decide)).trans run.mode,
      (keep.regs _ (by decide)).trans run.clear⟩,keep⟩
  cases b <;> rfl

theorem RootHit.rootPair (hit : RootHit l h g entry lists v j t d)
    (side : j = if b then 2 else 3) (point : Point l p veto a sa (ordinal b n) s)
    (prog : Progress h j s t c d) :
    RootPair l p veto b n t := by
  have lo : 2 ≤ j := by rw [side]; split <;> decide
  have hi : j < 4 := by rw [side]; split <;> decide
  have min : 4 ≤ h.count := by cases h <;> decide
  have high : j < 2*h.count := by omega
  have cell := hit.run.frames.placed.cells j (by omega) high
  have parent := (cell.installedNode lo high hit.ptr hit.run.root).1
  have ctrl : AtChild l p veto s :=
    ⟨point.ctrl.ctrl,point.ctrl.base,point.ctrl.link,point.ctrl.table,point.ctrl.fields,
      point.ctrl.carry,point.ctrl.more,point.ctrl.twins⟩
  have same : t.getMem (0x101040+24) = s.getMem (0x101040+24) := prog.cursor 1 (by omega)
  refine ⟨side ▸ parent,hit.run.mode,hit.run.frames.rootLeft,?_,?_,
    cutControl ctrl prog.ctrl prog.x3 (hit.run.ready.stack.trans ctrl.base.symm)
      (hit.run.clear.trans ctrl.twins.symm)⟩
  · have step := point.step
    rw [TopSeek.field,point.ctrl.node] at step
    rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,same]
    exact step
  · have clear := point.clear
    rw [TopSeek.field,point.ctrl.node] at clear
    rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,same]
    exact clear

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
