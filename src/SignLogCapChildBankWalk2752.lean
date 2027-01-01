import SignLogCapChildBankKeep2752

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

theorem slotFrame (bank : SlotBank (childLayout h) l p s b i (c i) xs ps ends)
    (side : i = if b then 2 else 3) (keep : HeapKeep h c s t)
    (f : Frames h t d v) (same : d i = c i)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h i) :
    SlotBank (childLayout h) l p t b i (d i) xs ps ends ∧
      ∀ k, ∀ x ∈ ps k, Allocated ((childLayout h).used d) t (remaining h i) x := by
  have lo : 2 ≤ i := by rw [side]; split <;> decide
  have hi : i < 4 := by rw [side]; split <;> decide
  have cap := (childCaps (h := h) lo hi).1
  have old : ∀ k, ∀ x ∈ ps k, (childLayout h).used c x := by
    intro k x hx
    obtain ⟨n,lt,eq⟩ := bank.slots k x hx
    have min : 4 ≤ h.count := by cases h <;> decide
    have room := (f.placed.window lo (by omega)).fits
    exact ⟨i,n,lo,lt,by omega,eq⟩
  have slots : BankSlots (childLayout h) i (d i) ps := by rw [same]; exact bank.slots
  have trees := fun k x hx => slotHeld f lo (slots k x hx)
  have ptr : (Site.owner l).childFrame b = framePtr i := by
    rw [side]
    cases b <;> rfl
  have pl := bank.planted
  refine ⟨⟨⟨?_,⟨⟨?_,pl.bank.dir.apart⟩,pl.bank.high,pl.bank.room⟩,?_,pl.cells⟩,slots⟩,
    fun k x hx => (trees k x hx).2.1⟩
  · rw [ptr]
    exact firstRootLimit f.placed lo hi
  · intro k
    have data := pl.bank.dir.contents k
    exact ⟨preserveChain data.chain (keep.headWord lo hi k)
      (fun x hx => keep.tailWord (old k x hx)),keep.recordList data.labels (old k)⟩
  · intro k x hx
    have tree := trees k x hx
    rw [height]
    exact ⟨tree.1,tree.2.1.weaken (childLayout h).used_sub⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
