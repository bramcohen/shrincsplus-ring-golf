import SignLogCapChildPaused2752
import SignLogCapChildFinishDeep2752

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

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (tipValue)
open Signer.OwnerTip (w)
open Signer.OwnerMenu (args requested)

def selectByte (entry : MachineState) (n b : Nat) :=
  (entry.getByte (w (0xffb400+2*n+b))).toNat

structure Successful (h : Height) (g : Hash) (entry : MachineState) (pos : Word)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel) : Prop where
  labels : ∀ j, 2 ≤ j → j < 2*h.count → Lazy.LabelList v j (lists j)
  nodup : ∀ j, 2 ≤ j → j < 2*h.count → (lists j).Nodup
  cap : ∀ j, 2 ≤ j → j < 2*h.count → (lists j).length ≤ (childLayout h).cap j
  join : ∀ j, 2 ≤ j → j < h.count →
    lists j = ((disc (sameTag (rowTag h j)) (lists (2*j)) (lists (2*j+1))
      (stopStep (lists (2*j)) (lists (2*j+1)))).take ((childLayout h).cap j)).map
      (joinValue g (joinHeader h.value.toNat j.log2 j) pos)
  tip : ∀ j, h.count ≤ j → j < 2*h.count → ∀ n (live : n < (lists j).length),
    tipValue g entry (j-h.count) (selectByte entry n 0) (selectByte entry n 1) = (lists j)[n]

theorem Successful.atIndex (a : Successful h g entry pos lists v) (lo : 2 ≤ j) (hi : j < 2*h.count)
    (n : Nat) (live : n < (lists j).length) : v j n = (lists j)[n] :=
  a.labels j lo hi n _ (List.getElem?_eq_getElem live)

private theorem tableShift (lt : n < 616) :
    w (32*n) >>> (4 : Nat) = w (2*n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,Signer.OwnerTip.w,Signer.OwnerTip.w,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32*n < 2^64),
    Nat.mod_eq_of_lt (by omega : 2*n < 2^64),Nat.shiftRight_eq_div_pow]
  omega

theorem selectByte_eq (fr : Frozen entry s) {f base b : Nat} (lt : n < 616) (side : b < 2) :
    Menu.Physical.choice (args s f base n) s b = selectByte entry n b := by
  have addr : (args s f base n).table b = w (0xffb400+2*n+b) := by
    change (w (32*n) >>> (4 : Nat)) + w 0xffb400 + w b = _
    rw [tableShift lt,BitVec.add_comm (w (2*n)),Signer.OwnerTip.w,Signer.OwnerTip.w,
      Signer.OwnerTip.w,Signer.OwnerTip.w,BitVec.ofNat_add,BitVec.ofNat_add]
  rw [Menu.Physical.choice,addr,selectByte,MachineState.getByte,fr]
  · rfl
  right; right
  rw [alignToDword_toNat,Signer.OwnerTip.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Successful.request (a : Successful h g entry pos lists v) (frames : Frames h s c v)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (fr : Frozen entry s)
    (live : c j < (lists j).length) :
    requested g entry s (frameNumber j) ((childLayout h).base j) (c j) = (lists j)[c j] := by
  have width := Heap.width h
  have count : 2 ≤ h.count := by cases h <;> decide
  have cell := frames.placed.cells j (by omega) hi
  have owner : (args s (frameNumber j) ((childLayout h).base j) (c j)).owner.toNat = j-h.count := by
    change (w (Signer.OwnerTip.read s (frameNumber j+40))).toNat = _
    rw [readFrame s j 40 (by omega),(cell.leaf leaf).2,Signer.OwnerTip.w,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨cap,_,eq,limit⟩ := cell.capacity
  have small : c j < 616 := by
    have room := frames.placed.room (i := j) (by omega) hi
      (lt_of_lt_of_le live (a.cap j (by omega) hi))
    have top := limit leaf
    have endEq := cell.count
    omega
  unfold requested
  simp only [owner,selectByte_eq fr small (by decide : 0 < 2),
    selectByte_eq fr small (by decide : 1 < 2)]
  exact a.tip j leaf hi _ live

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
