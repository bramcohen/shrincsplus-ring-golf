import SignLogCapChildEmptyBanks2752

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

open Alias29.U2752.LogHeads.Bucket (Site)
open Alias29.U2752.LogHeads.Bucket.Site (Point AtChild Pick ordinal ordinalFrames rootWindow)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (RootPair cutControl)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket (NewEntry group)
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (head Planted OwnerData ReadyArrival Insertion Inserted Boundary Fixed raised TwoBanks)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (PairMemory MenuSame)
open OwnerPath (top)
variable {X : OwnerData} {reserve : Nat}

theorem HeapKeep.zeroHeads (keep : HeapKeep h c s t) (lo : 2 ≤ i) (hi : i < 4)
    (zero : ∀ j, j < 64 → s.getMem (LogHeads.slot ((childLayout h).limit i) j) = 0) :
    ∀ k, LogHeads.Append.pointer t (head ((childLayout h).limit i) k) = 0 := by
  have cap := (childCaps (h := h) lo hi).1
  have room := (childLayout h).limit_room lo cap
  have sep := (childLayout h).ordered lo hi
  apply headZero lo cap
  intro j hj
  have addr : (LogHeads.slot ((childLayout h).limit i) j).toNat =
      (childLayout h).base i + 32*12250 + 8*j := by
    unfold LogHeads.slot Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.limit
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,cap]
    omega
  exact (keep.bank _ (by omega) (by omega)).trans (zero j hj)

theorem firstRootLimit (f : Placed (childLayout h) h t c)
    (lo : 2 ≤ i) (hi : i < 4) :
    LogHeads.Append.pointer t (framePtr i + 8) = (childLayout h).limit i := by
  have min : 4 ≤ h.count := by cases h <;> decide
  have e := f.limits i lo (by omega)
  have align : (framePtr i).toNat % 8 = 0 := by rw [Lazy.frame_nat (by omega)]; omega
  change (word t (framePtr i) 8).toNat = _ at e
  have eq := congrArg (BitVec.ofNat 64) e
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  exact (TopSeek.word_eq_getWord32 align t 8).symm.trans eq

theorem firstBanks (r : Ready h u s) (prog : Progress h 2 s t c d)
    (f : Placed (childLayout h) h t d) (l : OwnerOffer.Tree) (p : Place) :
    Planted (childLayout h).occupiedSpace l p t true [] ((childLayout h).limit 2)
      (fun _ => []) (head ((childLayout h).limit 2)) ∧
    Planted (childLayout h).occupiedSpace l p t false [] ((childLayout h).limit 3)
      (fun _ => []) (head ((childLayout h).limit 3)) := by
  obtain ⟨w,clear⟩ := r.clearBanks
  have lo := (childCaps (h := h) (j := 2) (by decide) (by decide)).1
  have hi := (childCaps (h := h) (j := 3) (by decide) (by decide)).1
  exact ⟨(childLayout h).planted (by decide) lo
    (firstRootLimit f (i := 2) (by decide) (by decide))
    (prog.heap.zeroHeads (i := 2) (by decide) (by decide) fun j hj => clear.zero j hj _ (.inl rfl)),
    (childLayout h).planted (by decide) hi
    (firstRootLimit f (i := 3) (by decide) (by decide))
    (prog.heap.zeroHeads (i := 3) (by decide) (by decide) fun j hj => clear.zero j hj _ (.inr rfl))⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
