import SignLogCapChildBumpData2752
import SignLogCapChildRootDraw2752

/-! See docs/reduction/SignLogCapChildSuccessorBanks2752.md. -/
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

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (wideInsertion bumpData)

theorem RootHit.bumpCut (hit : RootHit l h g entry lists v j s c)
    (a : Inputs h g entry lists v) (lo : 2 ≤ j) (near : j < 4)
    (root : RootPair l p veto b (c j) s)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h j - 1 + 1) :
    ∃ t, Prefix SignerLog.image g ownerStop s t 42 ∧
      TracePrefix g ownerStop s t 42 [request s] ∧
      Insertion (childLayout h).occupiedSpace l p veto b (c j) ((lists j)[c j]'hit.live) t ∧
      ChildReady t ∧ CacheOK g entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      (childLayout h).Filled (bump c j) (remaining h) (parentMod h) v t ∧
      Held ((childLayout h).used (bump c j)) t (remaining h j - 1 + 1) (TopHash.slot s) ∧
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
  have inside : (childLayout h).used (bump c j) (TopHash.slot s) :=
    ⟨j,c j,lo,by simp [bump],room,pos⟩
  obtain ⟨t,path,trace,call,ready,cache,fr,ctrl,keep,held,addr,zero,mem⟩ :=
    rootExtension hit.pc pair tab root hit.run.ready hit.run.cache hit.run.frozen a.choices
      ((childLayout h).used_pool c) ((childLayout h).margins lo room pos)
      ((childLayout h).pool.entry _ slot) inside ((childLayout h).used_bump j) height hit.left hit.right
  rw [hit.reply] at call
  have small : (s.getReg .x4).toNat < 0x104000 := by
    rw [hit.ptr,Lazy.frame_nat (by omega)]
    omega
  have depth : remaining h j - 1 + 1 = remaining h j := by
    rcases show j = 2 ∨ j = 3 by omega with rfl|rfl <;> cases h <;> rfl
  have filled := bumpData frames.filled lo room pos small mem keep cache a.choices fr call addr held
    (a.listsOK.atIndex lo high _ hit.live) depth (childCaps lo near).2
  exact ⟨t,path,trace,wideInsertion call,ready,cache,fr,ctrl,filled,held,addr,zero,mem⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
