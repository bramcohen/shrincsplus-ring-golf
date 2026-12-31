import SignLogCapChildReturnUpdate2752

/-! See docs/reduction/SignLogCapChildSuccessorBanks2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (endAt)
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open TopSeek (word)

variable {h : Height} {s t entry : MachineState} {i j n k : Nat} {c : Nat → Nat} {v : Nat → Nat → RowLabel}
variable {y : RowLabel} {g : Hash} {l : OwnerOffer.Tree}
open Alias29.U2752.LogHeads.Bucket (Site)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {u : MachineState}
open Alias29.U2752.LogHeads.Bucket.Site (head)
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site (Boundary)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (afterEnd)
open Heap (Update)

theorem BankReturn.changed {w : MachineState}
    (ret : BankReturn h g entry l p veto b n y s w)
    (side : j = if b then 2 else 3) (ptr : s.getReg .x4 = framePtr j) :
    ∃ z, Update s z j 1 ∧ Boundary (.owner l) z w := by
  obtain ⟨t,u,link,mem,_,_,addr,call,cell,ins,out,_,_,_⟩ := ret
  have eq : (Site.owner l).childFrame b = framePtr j := by rw [side]; cases b <;> rfl
  have near : j < 4 := by rw [side]; cases b <;> decide
  have low := ((childLayout h).pool.link cell).1
  have small : (framePtr j).toNat < 0x103000 := by rw [Lazy.frame_nat (by omega)]; omega
  have high : 0x101000 ≤ (framePtr j).toNat := by rw [Lazy.frame_nat (by omega)]; omega
  refine ⟨_,⟨by omega,?_,?_,?_⟩,out⟩
  · have start := ins.item (childLayout h).pool cell call.node 0
    rw [Site.itemPtr,Site.itemPtr,eq,show BitVec.ofNat 64 (32*0) = 0#64 from rfl,
      BitVec.add_zero,BitVec.add_zero] at start
    rw [start,TopSeek.first,TopSeek.first,mem.frames _ (by omega) (by omega)]
  · have last := afterEnd call (childLayout h).pool ins out
    rw [eq,addr] at last
    have align : (framePtr j).toNat % 8 = 0 := by rw [Lazy.frame_nat (by omega)]; omega
    have endWord : word w (framePtr j) 4 = TopHash.slot s + 32 :=
      (TopSeek.word_eq_getWord32 align w 4).trans last
    have head := ownerBoundaryKeep out (framePtr j) high small (by rw [side]; cases b <;> decide)
    rw [word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero,head] at endWord
    have valid := mem.valid.2.1
    have off : (32 : Word).toNat = 32 := rfl
    have fin := congrArg BitVec.toNat endWord
    rw [BitVec.toNat_add_of_lt (by omega),Heap.slot_eq ptr,off] at fin
    rw [endAt,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero]
    exact fin
  · intro z lo hi ne _
    exact (ins.keepChild call.node z (by rintro rfl; omega) (by rw [eq]; exact ne)).trans
      (mem.frames z (by omega) (by omega))

theorem BankReturn.framePair {w : MachineState}
    (ret : BankReturn h g entry l p veto b n y s w)
    (side : j = if b then 2 else 3) (ptr : s.getReg .x4 = framePtr j)
    (f : Frames h s c v) (room : c j < (childLayout h).cap j)
    (filled : (childLayout h).Filled (bump c j) (remaining h) (parentMod h) v w) :
    Frames h w (bump c j) v := by
  obtain ⟨z,upd,out⟩ := ret.changed side ptr
  have lo : 2 ≤ j := by rw [side]; cases b <;> decide
  have hi : j < 2*h.count := by rw [side]; cases b <;> cases h <;> decide
  have mid := ownerAppended f.placed upd lo hi room
  have first : Static h z := f.fields.move upd.bound upd.keep
  exact ⟨boundaryPlaced out mid,first.move (ownerUpdate out).bound (ownerUpdate out).keep,filled⟩

#print axioms BankReturn.changed
#print axioms BankReturn.framePair
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
