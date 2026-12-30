import SignLogCapChildFilledRow2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.OwnerTip (w)
open Signer.Scan.Stores.Owner (framePtr)
open Signer.Scan.Stores.Owner.Lazy (Records Parent Row openAt count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
set_option autoImplicit false
set_option maxHeartbeats 1300000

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

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout
