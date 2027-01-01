import SignLogCapChildRootDraw2752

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
open Alias29.U2752.LogHeads.Bucket.Site (Insertion)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (rootExtension PairMemory OccupiedFrame)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (TracePrefix)
open OwnerPath (top)

theorem RootHit.cut (hit : RootHit l h g entry lists v j s c)
    (a : Inputs h g entry lists v) (lo : 2 ≤ j) (near : j < 4)
    (root : RootPair l p veto b (c j) s)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h j - 1 + 1) :
    ∃ t, Prefix SignerLog.image g ownerStop s t 42 ∧
      TracePrefix g ownerStop s t 42 [request s] ∧
      Insertion (childLayout h).occupiedSpace l p veto b (c j) ((lists j)[c j]'hit.live) t ∧
      ChildReady t ∧ CacheOK g entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      OccupiedFrame ((childLayout h).used c) s t ∧
      Held (childLayout h).occupiedSpace t (remaining h j - 1 + 1) (TopHash.slot s) ∧
      t.getReg .x8 = TopHash.slot s ∧ LogHeads.Append.pointer t (t.getReg .x8+28) = 0 ∧
      PairMemory s t := by
  have min : 4 ≤ h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  have high : j < 2*h.count := by omega
  have room := hit.live.trans_le (a.listsOK.cap j lo high)
  have pair := pairFromHeld lo (by omega) hit.ptr hit.run.root hit.run.ready hit.left hit.right
  have frames := hit.run.frames
  have tab := frames.fields.table frames.placed lo hi hit.ptr room
  rw [(childCaps (h := h) lo near).2] at tab
  have pos : (TopHash.slot s).toNat = (childLayout h).slot j (c j) :=
    (Heap.slot_eq hit.ptr).trans (frames.placed.window lo high).endEq
  have slot : (childLayout h).occupiedSpace (TopHash.slot s) := ⟨j,c j,lo,room,pos⟩
  obtain ⟨t,path,trace,call,rest⟩ :=
    rootExtension hit.pc pair tab root hit.run.ready hit.run.cache hit.run.frozen a.choices
      ((childLayout h).used_pool c) ((childLayout h).margins lo room pos)
      ((childLayout h).pool.entry _ slot) slot (childLayout h).used_sub height hit.left hit.right
  rw [hit.reply] at call
  exact ⟨t,path,trace,call,rest⟩

theorem Running.pendingRoot (run : Running h g entry lists v (fun _ => True) s c)
    (a' : Inputs h g entry lists v) (side : j = if b then 2 else 3)
    (point : Point l p veto a sa (ordinal b (c j)) s)
    (live : c j < (lists j).length)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h j - 1 + 1) :
    ∃ u t d r, Prefix SignerLog.image g ownerStop s u r ∧
      RootHit l h g entry lists v j u d ∧ Progress h j s u c d ∧ d j = c j ∧
      spent h s c + r + 42 ≤ spent h u d + 95 ∧
      Prefix SignerLog.image g ownerStop u t 42 ∧ TracePrefix g ownerStop u t 42 [request u] ∧
      Insertion (childLayout h).occupiedSpace l p veto b (c j) (lists j)[c j] t ∧
      ChildReady t ∧ CacheOK g entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      Held (childLayout h).occupiedSpace t (remaining h j - 1 + 1) (TopHash.slot u) ∧
      t.getReg .x8 = TopHash.slot u ∧ LogHeads.Append.pointer t (t.getReg .x8+28) = 0 ∧
      PairMemory u t := by
  have lo : 2 ≤ j := by rw [side]; split <;> decide
  have near : j < 4 := by rw [side]; split <;> decide
  have min : 4 ≤ h.count := by cases h <;> decide
  have small : c j < 12250 := (live.trans_le (a'.listsOK.cap j lo (by omega))).trans_eq
    (childCaps lo near).1
  obtain ⟨z,_,path,pc,ptr,start,keep⟩ := run.rootDraw point small
  rw [← side] at ptr
  obtain ⟨u,d,r,walk,hit,moved,same,cost⟩ := start.rootHit a' lo near pc ptr live
  obtain ⟨first,free⟩ := Progress.unchanged (h := h) (c := c) keep (by omega : j < 128)
  have prog := first.trans moved
  have root := hit.rootPair side point prog
  rw [← same] at root
  obtain ⟨t,back,trace,call,ready,cache,fr,ctrl,_,tree,addr,zero,mem⟩ := hit.cut a' lo near root height
  have value : (lists j)[d j]'hit.live = (lists j)[c j] := by simp only [same]
  rw [value,same] at call
  exact ⟨u,t,d,_,path.trans walk,hit,prog,same,by omega,back,trace,call,ready,cache,fr,
    fun z hz => (ctrl z hz).trans (prog.ctrl z hz),tree,addr,zero,mem⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
