import SignLogCapChildPrefix2752
import SignLogCapChildBatchHit2752

namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1600000

section
open Signer.OwnerTip (w)
open Signer.Scan.Stores.Owner (framePtr)
open Signer.Scan.Stores.Owner.Lazy (Row Tagged count drawn partner record)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
variable {s t : MachineState} {H j n k i m d : Nat} {L : Layout H}
    {occ depth modulus : Nat → Nat} {value : Nat → Nat → RowLabel}
    {x : RowLabel} {ys : List RowLabel}

theorem Filled.fixed (a : L.Filled occ depth modulus value s)
    (stay : Fixed s t) : L.Filled occ depth modulus value t := by
  have frame := stay.framePool (L.used_pool occ)
  intro r hr u hu
  have old := a r hr u hu
  have root := old.held.2.1.root
  have valid := old.held.1.basic.1
  refine ⟨frameHeld frame old.held,?_,?_⟩
  · rw [Record,frame.first _ root,frame.second _ root]
    exact old.data
  · have lo := valid.1
    have bound := valid.2.1
    have off : (24 : Word).toNat = 24 := rfl
    have addr : fixedAddr (w (L.slot r u)+24) := by
      unfold fixedAddr
      rw [BitVec.toNat_add_of_lt (by omega)]
      omega
    unfold TopSeek.label TopSeek.word
    rw [show alignToDword 24#64 = 24 by rfl,stay _ addr]
    exact old.tag

theorem Filled.atRecord (a : L.Filled occ depth modulus value s)
    (hj : 2 ≤ j) (hi : i < occ j)
    (start : TopSeek.first s (framePtr j) = w (L.base j)) :
    SlotData (L.used occ) s (depth j) (modulus j) (record s j i) (value j i) := by
  rw [record,start]
  change SlotData _ _ _ _ (w (L.base j) + w (32*i)) _
  rw [← BitVec.ofNat_add]
  exact a j hj i hi

open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex

theorem Filled.row (a : L.Filled occ depth modulus value s) (b : Row s j n k)
    (start : TopSeek.first s (framePtr (drawIndex j n)) = w (L.base (drawIndex j n)))
    (other : TopSeek.first s (framePtr (peerIndex j n)) = w (L.base (peerIndex j n)))
    (haveDraw : n/2 < occ (drawIndex j n)) (havePeer : count n ≤ occ (peerIndex j n))
    (hd : depth (drawIndex j n) = d) (hp : depth (peerIndex j n) = d)
    (md : modulus (drawIndex j n) = m) (mp : modulus (peerIndex j n) = m)
    (one : value (drawIndex j n) (n/2) = x) (len : ys.length = count n-k)
    (many : ∀ r (hr : r < ys.length), value (peerIndex j n) (k+r) = ys[r]) :
    Tagged s j n k m x ys ∧ Held (L.used occ) s d (drawn s j n) ∧
    Record s (drawn s j n) x ∧
    ∀ r (hr : r < ys.length), Held (L.used occ) s d (partner s j n (k+r)) ∧
      Record s (partner s j n (k+r)) ys[r] := by
  have lo := b.low
  have active := a.atRecord (by unfold drawIndex; omega) haveDraw start
  rw [hd,md,one] at active
  have prev (r : Nat) (hr : r < ys.length) :
      SlotData (L.used occ) s d m (partner s j n (k+r)) ys[r] := by
    have slot := a.atRecord (by unfold peerIndex; omega)
      (show k+r < occ (peerIndex j n) by omega) other
    rw [hp,mp,many r hr] at slot
    exact slot
  exact ⟨⟨len,active.tag,fun r hr => (prev r hr).tag⟩,active.held,active.data,
    fun r hr => ⟨(prev r hr).held,(prev r hr).data⟩⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.OwnerTip (w)
open Signer.Scan.Stores.Owner (framePtr)
open Signer.Scan.Stores.Owner.Lazy (Records Row openAt count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {H i j k n r : Nat} {s : MachineState} {L : Layout H}

structure Window (L : Layout H) (s : MachineState) (i n : Nat) : Prop where
  index : 2 ≤ i
  fits : n ≤ L.cap i
  baseEq : TopSeek.first s (framePtr i) = w (L.base i)
  endEq : (TopSeek.word s (framePtr i) 4).toNat = L.slot i n
  limitEq : (TopSeek.word s (framePtr i) 8).toNat = L.slot i (L.cap i)

theorem Window.room (a : L.Window s i n) (lt : n < L.cap i) : openAt s i := by
  right
  rw [BitVec.ult,decide_eq_true_eq,a.endEq,a.limitEq]
  unfold slot
  omega

theorem Window.records (a : L.Window s i n) (le : r ≤ n) : Records s i r := by
  have last : 0x104000 + 72 * slotsF H < 0x800000 := by
    rcases L.height with rfl | rfl | rfl
    · exact storage_end.1
    · exact storage_end.2.1
    · exact storage_end.2.2
  have hi := a.index
  have cap := a.fits
  have endBound := L.bound (i+1) (by omega)
  rw [L.step i hi] at endBound
  have start : (TopSeek.first s (framePtr i)).toNat = L.base i := by
    rw [a.baseEq,w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    unfold base
    omega
  constructor <;> simp only [start,a.endEq,slot,base,MEMORY_BYTES] <;> omega

theorem installedRow (lo : 2 ≤ j) (hi : j < 64)
    (root : s.getReg .x6 = 0x101040) (pass : s.getReg .x7 = 0)
    (left : TopSeek.word s (framePtr j) 16 = framePtr (2*j))
    (step : (TopSeek.word s (framePtr j) 24).toNat = n)
    (one : L.Window s (drawIndex j n) (n/2+1))
    (two : L.Window s (peerIndex j n) (count n)) (seen : k ≤ count n) :
    Row s j n k :=
  ⟨⟨by omega,hi,root,pass,left,step⟩,one.records le_rfl,two.records le_rfl,seen⟩
end

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout
