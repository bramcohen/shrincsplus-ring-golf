import SignLogCapChildBankReturn2752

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
open Alias29.U2752.LogHeads.Bucket (Record)
open Alias29.U2752.LogHeads.Bucket.Site (Planted head Allocated preserveChain)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (SlotBank SlotBanks BankSlots alignedTail)
open Alias29.U2752.LogHeads.Append (pointer)
open OwnerPath (top)
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket (NewEntry group)
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (OwnerData ReadyArrival Insertion Inserted Boundary raised LinkCell)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (PairMemory MenuSame)
variable {X : OwnerData} {reserve : Nat}

theorem RootHit.bankStep (hit : RootHit l h g entry lists v j t d)
    (inputs : Inputs h g entry lists v)
    (side : j = if b then 2 else 3) (other : r = if !b then 2 else 3)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h 2 - 1 + 1)
    (point : Point l p veto a sa (ordinal b (c j)) s)
    (banks : SlotBanks (childLayout h) l p s b j r (c j) (c r) ((lists j).take (c j)) ys)
    (fresh : NewEntry (bankTag 0) (lists j) (c j) y)
    (prog : Progress h j s t c d) (same : d j = c j)
    (path : Prefix SignerLog.image g ownerStop s t n) (budget : n+12374+reserve ≤ m)
    (next : ∀ w, BankReturn h g entry l p veto b (c j) y t w →
      (childLayout h).Filled (bump d j) (remaining h) (parentMod h) v w →
      SlotBanks (childLayout h) l p w b j r (c j+1) (c r) ((lists j).take (c j+1)) ys →
      X (ordinal b (c j)+1) w reserve) :
    ReadyArrival g l p veto a sa X (ordinal b (c j)) b y
      (group (bankTag 0) (bankTag 0 y) ys) s m := by
  have lo : 2 ≤ j := by rw [side]; cases b <;> decide
  have hi : j < 4 := by rw [side]; cases b <;> decide
  have rlo : 2 ≤ r := by rw [other]; cases b <;> decide
  have rhi : r < 4 := by rw [other]; cases b <;> decide
  have deg : top (PathWire.owner (PathWire.profile p)) = remaining h j - 1 + 1 := by
    rw [height,side]
    cases b <;> rfl
  have root := hit.rootPair side point prog
  rw [← same] at root
  obtain ⟨z,cut,_,call,ready,cache,fr,_,filled,_,addr,zero,mem⟩ :=
    hit.bumpCut inputs lo hi root deg
  have value : (lists j)[d j]'hit.live = y := by
    apply Option.some.inj
    exact (List.getElem?_eq_getElem hit.live).symm.trans (by rw [same]; exact fresh.item)
  rw [value,same] at call
  have f := hit.run.frames
  have min : 4 ≤ h.count := by cases h <;> decide
  have high : j < 2*h.count := by omega
  have room := hit.live.trans_le (inputs.listsOK.cap j lo high)
  have cap := (childCaps (h := h) lo hi).1
  have pos : (TopHash.slot t).toNat = (childLayout h).slot j (d j) :=
    (Heap.slot_eq hit.ptr).trans (f.placed.window lo high).endEq
  have unused := (childLayout h).unused lo room pos
  rw [same] at pos
  obtain ⟨ps,ends,qs,peer,left,right,apart,ours,theirs⟩ :=
    walkBanks f side other prog same height banks
  refine call.filledArrival mem filled pos addr lo cap rlo (childCaps rlo rhi).1
    (childLayout h).used_sub unused fresh (by omega) left right apart ours theirs zero
    path cut budget prog.ctrl point.ctx ready ?_
  intro link cell u ins w out fixed rw' menu full after
  exact next w ⟨z,u,link,mem,cache,fr,addr,call,cell,ins,out,fixed,rw',menu⟩ full after

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
