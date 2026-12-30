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

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (afterEnd afterKeep)
open Heap (Update)

theorem ownerBoundaryKeep (out : Boundary (.owner l) s t) (z : Word)
    (lo : 0x101000 ≤ z.toNat) (hi : z.toNat < 0x103000)
    (ne : z ≠ framePtr 1+24) : t.getMem z = s.getMem z :=
  out.keep z (by unfold Site.safe; omega) ne

theorem ownerUpdate (out : Boundary (.owner l) s t) : Update s t 1 0 := by
  have head := ownerBoundaryKeep out (framePtr 1) (by decide) (by decide) (by decide)
  refine ⟨by decide,?_,?_,fun z lo hi _ ne => ownerBoundaryKeep out z lo hi ne⟩
  · rw [TopSeek.first,TopSeek.first,head]
  · rw [endAt,endAt,word,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
        BitVec.add_zero,head,Nat.mul_zero,Nat.add_zero]

theorem boundaryPlaced (out : Boundary (.owner l) s t) (pl : Placed (childLayout h) h s c) :
    Placed (childLayout h) h t c := by
  have upd := ownerUpdate out
  have hi : 1 < 2*h.count := by cases h <;> decide
  have moved := pl.toInventory.move upd (by simpa using (pl.cells 1 le_rfl hi).size)
  have eq : Heap.bump c 1 0 = c := by funext i; simp [Heap.bump]
  rw [eq] at moved
  exact pl.move moved upd

theorem ownerAppended (pl : Placed (childLayout h) h s c) (upd : Update s t j 1)
    (lo : 2 ≤ j) (hi : j < 2*h.count) (room : c j < (childLayout h).cap j) :
    Placed (childLayout h) h t (bump c j) := by
  have inc := pl.toInventory.append upd (by omega) hi (pl.room lo hi room)
  have eq : Heap.bump c j 1 = bump c j := by
    funext r
    simp only [Heap.bump,bump]
    split <;> simp
  rw [eq] at inc
  exact pl.move inc upd

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
