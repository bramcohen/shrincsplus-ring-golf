import SignLogCapChildOwnerState2752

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

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial rebase)

theorem ownerAdvance (run : Running h g entry lists v (fun _ => True) s c)
    (inputs : Inputs h g entry lists v)
    (side : j = if b then 2 else 3) (other : r = if !b then 2 else 3)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h 2 - 1 + 1)
    (point : Point l p veto a sa (ordinal b (c j)) s)
    (banks : SlotBanks (childLayout h) l p s b j r (c j) (c r)
      ((lists j).take (c j)) ((lists r).take (c r)))
    (left : c 2 = (ordinal b (c j)+1)/2) (right : c 3 = ordinal b (c j)/2)
    (fresh : NewEntry (bankTag 0) (lists j) (c j) y)
    (small : c j < 12250) (budget : budgetAt h s c (ordinal b (c j)) ≤ m) :
    ReadyArrival g l p veto a sa (OwnerState h g l p lists v) (ordinal b (c j)) b y
      (group (bankTag 0) (bankTag 0 y) ((lists r).take (c r))) s m := by
  have lo : 2 ≤ j := by rw [side]; cases b <;> decide
  have hi : j < 4 := by rw [side]; cases b <;> decide
  have limit : ordinal b (c j) < 24500 := by unfold ordinal; split <;> omega
  obtain ⟨live,_⟩ := List.getElem?_eq_some_iff.mp fresh.item
  obtain ⟨z,_,path,pc,ptr,start,keep⟩ := run.rootDraw point small
  rw [← side] at ptr
  obtain ⟨t,d,n,walk,hit,moved,same,cost⟩ := start.rootHit inputs lo hi pc ptr live
  obtain ⟨first,free⟩ := Progress.unchanged (h := h) (c := c) keep (by omega : j < 128)
  have prog := first.trans moved
  have room := hit.reserve inputs lo hi limit (n := 13+n) (by omega) budget
  refine hit.bankStep inputs side other height point banks fresh prog same (path.trans walk) room ?_
  intro w ret filled after
  obtain ⟨next,ok,charge⟩ := hit.returnRunning inputs side ret filled
  apply ownerNext side other left right prog same next ok after
  rw [budgetAt,charge]

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
