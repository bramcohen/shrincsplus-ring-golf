import SignLogCapChildFrames2752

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

open Lazy (ScanData ScanSuffix count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)

variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

theorem childDepth (lo : 2 ≤ j) (hi : j < h.count) (left : 2*j ≤ i) (right : i < 2*j+2) :
    remaining h i + 1 = remaining h j := by
  have pos : j ≠ 0 := by omega
  have first := Nat.log2_self_le pos
  have last := ((Nat.log2_eq_iff pos).mp rfl).2
  have depth : j.log2 < h.value.toNat := by
    by_contra! bad
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    unfold Height.count at hi
    omega
  have next : i.log2 = j.log2+1 := by
    rw [Nat.log2_eq_iff (by omega),pow_succ,pow_succ,pow_succ]
    rw [pow_succ] at last
    constructor <;> omega
  rw [remaining,remaining,next]
  omega

theorem Frames.scanData (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0)
    (step : (word s (framePtr j) 24).toNat = n)
    (draw : c (drawIndex j n) = n/2+1) (other : c (peerIndex j n) = count n)
    (suffix : ScanSuffix v j n k x zs) :
    ScanData (childLayout h) c (remaining h) (parentMod h) v s j n k
      (rowModulus (moduli h) 1 j) (remaining h j - 1) x zs := by
  have size := (Heap.width h).2
  have parent := a.placed.cells j (by omega) (by omega)
  have one := a.placed.window (i := drawIndex j n) (by unfold drawIndex; omega)
    (by unfold drawIndex; omega)
  have two := a.placed.window (i := peerIndex j n) (by unfold peerIndex; omega)
    (by unfold peerIndex; omega)
  rw [draw] at one
  rw [other] at two
  refine ⟨lo,by omega,root,mode,parent.inner hi,step,one,two,draw,other,?_,?_,?_,?_,a.filled,suffix⟩
  · have := childDepth (i := drawIndex j n) lo hi (by unfold drawIndex; omega)
      (by unfold drawIndex; omega)
    omega
  · have := childDepth (i := peerIndex j n) lo hi (by unfold peerIndex; omega)
      (by unfold peerIndex; omega)
    omega
  · rw [parentMod,show drawIndex j n / 2 = j by unfold drawIndex; omega]
  · rw [parentMod,show peerIndex j n / 2 = j by unfold peerIndex; omega]

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
