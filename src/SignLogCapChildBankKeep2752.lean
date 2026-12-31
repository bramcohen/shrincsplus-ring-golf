import SignLogCapChildFirstBanks2752
import SignLogCapChildBankSlots2752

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

theorem HeapKeep.recordList {ws : List Word} (keep : HeapKeep h c s t)
    (rel : List.Forall₂ (Record s) ws xs)
    (old : ∀ x ∈ ws, (childLayout h).used c x) :
    List.Forall₂ (Record t) ws xs := by
  induction rel with
  | nil => exact .nil
  | cons data _ ih =>
    have a := old _ (List.mem_cons_self ..)
    refine .cons ?_ (ih fun w hw => old w (List.mem_cons_of_mem _ hw))
    have first := keep.records _ a 0 (by decide)
    simp only [show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x] at first
    unfold Record
    rw [first,keep.records _ a 8 (by decide)]
    exact data

theorem HeapKeep.tailWord (keep : HeapKeep h c s t) (old : (childLayout h).used c q) :
    pointer t (q+28) = pointer s (q+28) := by
  have e := ((childLayout h).used_pool c).entry q old
  have eq : alignToDword (q+28) = q+24 := by
    have off : (24 : Word).toNat = 24 := rfl
    apply BitVec.eq_of_toNat_eq
    rw [alignedTail e,BitVec.toNat_add_of_lt (by have := e.2.1; omega)]
    omega
  unfold pointer
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,eq,keep.records q old 24 (by decide)]

theorem HeapKeep.headWord (keep : HeapKeep h c s t) (lo : 2 ≤ i) (hi : i < 4) (k : Fin 128) :
    pointer t (head ((childLayout h).limit i) k) =
      pointer s (head ((childLayout h).limit i) k) := by
  have cap := (childCaps (h := h) lo hi).1
  have room := (childLayout h).limit_room lo cap
  have sep := (childLayout h).ordered lo hi
  have bounds : 0x104000 ≤ (alignToDword (head ((childLayout h).limit i) k)).toNat ∧
      (alignToDword (head ((childLayout h).limit i) k)).toNat < (childLayout h).base 4 := by
    rw [alignToDword_toNat,(childLayout h).head_nat lo cap]
    omega
  unfold pointer
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,keep.bank _ bounds.1 bounds.2]

theorem slotHeld (frames : Frames h t d v) (lo : 2 ≤ i)
    (witness : ∃ n, n < d i ∧ q.toNat = (childLayout h).slot i n) :
    Held ((childLayout h).used d) t (remaining h i) q := by
  obtain ⟨n,lt,eq⟩ := witness
  have held := (frames.filled i lo n lt).held
  rw [← eq,Signer.OwnerTip.w,BitVec.ofNat_toNat,BitVec.setWidth_eq] at held
  exact held

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
