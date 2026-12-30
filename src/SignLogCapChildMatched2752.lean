import SignLogCapChildJoin2752
import SignLogCapChildTwin2752
import SignLogCapChildLive2752
import OwnerMatched2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Lower (children)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {s t u : MachineState} {x y : RowLabel} {a : BitVec 256} {n m : Nat}

theorem pairValue (q : Hash) {hdr pos : Word} (header : TopHash.header s = hdr)
    (position : s.getMem 0x2008 = pos)
    (left : Record s (s.getReg .x17) x) (right : Record s (s.getReg .x18) y) :
    decoded (q (OwnerMatched.request s)) = joinValue q hdr pos (x,y) := by
  have words : TopHash.pairWords s = joinWords hdr pos (x,y) := by
    funext j
    match j with
    | 0 => exact header
    | 1 => exact position
    | 2 => exact left.1
    | 3 => exact left.2
    | 4 => exact right.1
    | 5 => exact right.2
    | _+6 => rfl
  rw [OwnerMatched.request,TopHash.packet,words]
  rfl

theorem pairLimbs (a : BitVec 256) :
    Encodes (decoded a) (a.extractLsb' 0 64) (TopHash.high a) := by
  rw [TopHash.high,BitVec.or_comm]
  exact limbs a

theorem pairRecord (fresh : HT3.Matched.Fresh s u a n m) (mem : t.mem = u.mem) :
    Record t (TopHash.slot s) (decoded a) := by
  have eq : t.getMem = u.getMem := by funext z; unfold MachineState.getMem; rw [mem]
  rw [Record,eq,fresh.loMem,fresh.hiMem,fresh.low,fresh.highWord]
  exact pairLimbs a

private theorem roundTrip {p : Word} (small : p.toNat < 2^32) :
    (p.truncate 32).zeroExtend 64 = p := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth,Nat.mod_eq_of_lt small]

theorem pairLinks (fresh : HT3.Matched.Fresh s u a n m) (mem : t.mem = u.mem)
    (left : (s.getReg .x17).toNat < 2^32) (right : (s.getReg .x18).toNat < 2^32) :
    children t (TopHash.slot s) = (s.getReg .x17,s.getReg .x18) := by
  obtain ⟨v,_,pos,entry⟩ := fresh.saved
  have eq : t.getMem = u.getMem := by funext z; unfold MachineState.getMem; rw [mem]
  simp only [children,eq,← pos,entry.left,entry.right,roundTrip left,roundTrip right]

theorem pairTree {P : Word → Prop} {j : Nat} (fresh : HT3.Matched.Fresh s u a n m)
    (mem : t.mem = u.mem)
    (valid : Signer.Scan.Stores.OwnerOffer.Entry (TopHash.slot s)) (slot : P (TopHash.slot s))
    (left : EntryTree t j (s.getReg .x17) ∧ Allocated P t j (s.getReg .x17) ∧
      LiveLeaves t j (s.getReg .x17))
    (right : EntryTree t j (s.getReg .x18) ∧ Allocated P t j (s.getReg .x18) ∧
      LiveLeaves t j (s.getReg .x18)) :
    EntryTree t (j+1) (TopHash.slot s) ∧ Allocated P t (j+1) (TopHash.slot s) ∧
      LiveLeaves t (j+1) (TopHash.slot s) := by
  have l := left.1.basic.1.2.1
  have r := right.1.basic.1.2.1
  have eq := pairLinks fresh mem (by omega) (by omega)
  have data := pairRecord fresh mem
  obtain ⟨tree,area⟩ := joined (j := j) valid slot data
    (by rw [eq]; exact ⟨left.1,left.2.1⟩) (by rw [eq]; exact ⟨right.1,right.2.1⟩)
  exact ⟨tree,area,by rw [LiveLeaves,eq]; exact ⟨left.2.2,right.2.2⟩⟩

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
