import SignLogCapChildSuffix2752
import SignLogCapChildWindow2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket (Record)
open Alias29.U2752.LogHeads.Bucket.Site (Fixed fixedAddr)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (word)
set_option autoImplicit false
set_option maxHeartbeats 1600000

structure ScanData {H : Nat} (L : Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout H) (occ depth modulus : Nat → Nat)
    (value : Nat → Nat → RowLabel) (s : MachineState) (j n k m i : Nat)
    (x : RowLabel) (zs : List RowLabel) : Prop where
  low : 2 ≤ j
  high : j < 64
  root : s.getReg .x6 = 0x101040
  pass : s.getReg .x7 = 0
  left : word s (framePtr j) 16 = framePtr (2*j)
  step : (word s (framePtr j) 24).toNat = n
  active : L.Window s (source j n) (n/2+1)
  other : L.Window s (peer j n) (count n)
  drawnCount : occ (source j n) = n/2+1
  peerCount : occ (peer j n) = count n
  drawnDepth : depth (source j n) = i
  peerDepth : depth (peer j n) = i
  drawnMod : modulus (source j n) = m
  peerMod : modulus (peer j n) = m
  filled : L.Filled occ depth modulus value s
  suffix : ScanSuffix value j n k x zs

variable {H j n k m i : Nat} {L : Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout H} {occ depth modulus : Nat → Nat}
  {value : Nat → Nat → RowLabel} {s u : MachineState} {x : RowLabel} {zs : List RowLabel}

theorem ScanData.row (b : ScanData L occ depth modulus value s j n k m i x zs) :
    Row s j n k :=
  Layout.installedRow b.low b.high b.root b.pass b.left b.step b.active b.other b.suffix.seen

theorem ScanData.inputs (b : ScanData L occ depth modulus value s j n k m i x zs) :
    Tagged s j n k m x zs ∧ Held (L.used occ) s i (drawn s j n) ∧
    Record s (drawn s j n) x ∧
    ∀ r (hr : r < zs.length), Held (L.used occ) s i (partner s j n (k+r)) ∧
      Record s (partner s j n (k+r)) zs[r] :=
  b.filled.row b.row b.active.baseEq b.other.baseEq (by rw [b.drawnCount]; omega)
    b.peerCount.ge b.drawnDepth b.peerDepth b.drawnMod b.peerMod
    b.suffix.drawnEq b.suffix.len b.suffix.peerEq

theorem ScanData.move (b : ScanData L occ depth modulus value s j n k m i x zs)
    (mem : ∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) :
    L.Filled occ depth modulus value u := by
  apply b.filled.fixed
  intro z hz
  apply mem
  intro eq
  have hj := b.high
  have addr := frame_nat (j := j) (by omega)
  have off : (24 : Word).toNat = 24 := rfl
  unfold fixedAddr at hz
  rw [eq,BitVec.toNat_add_of_lt (by omega)] at hz
  omega

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
