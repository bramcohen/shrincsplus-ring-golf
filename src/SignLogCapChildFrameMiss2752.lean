import SignLogCapChildFrameScan2752
import SignLogCapChildFramesDeep2752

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

theorem Frames.miss (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0) (clear : s.getReg .x26 = 0)
    (step : (word s (framePtr j) 24).toNat = n)
    (draw : c (drawIndex j n) = n/2+1) (other : c (peerIndex j n) = count n)
    (suffix : ScanSuffix v j n k x zs) (atRow : AtRow (siteHeight l) s t j n k)
    (modEq : rowModulus (moduli h) 1 j = m) (batch : Batch m us vs (c j) n x zs)
    (empty : zs.filter (sameTag m x) = []) (room : c j < (childLayout h).cap j)
    (left : Lazy.LabelList v (2*j) us) (right : Lazy.LabelList v (2*j+1) vs)
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK g entry s) :
    ∃ u, Prefix SignerLog.image g ownerStop t u (4*(count n-k)+36) ∧ u.pc = l.seek ∧
      u.getReg .x4 = framePtr (drawIndex j (n+1)) ∧
      u.getReg .x6 = 0x101040 ∧ u.getReg .x7 = 0 ∧ u.getReg .x26 = 0 ∧ u.getReg .x3 = s.getReg .x3 ∧
      ChildReady u ∧ Frozen entry u ∧ CacheOK g entry u ∧ ControlMemory s u ∧
      Frames h u c v ∧ (word u (framePtr j) 24).toNat = n+1 ∧ word u (framePtr j) 28 = 0 ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) ∧
      c (drawIndex j (n+1)) = (n+1)/2 ∧ c (peerIndex j (n+1)) = count (n+1) ∧
      ∃ x' ys, Batch m us vs (c j) (n+1) x' ys ∧ ScanSuffix v j (n+1) 0 x' ys := by
  have row := a.scanData lo hi root mode step draw other suffix
  rw [modEq] at row
  have high : j < 2*h.count := by omega
  obtain ⟨u,run,pc,node,index,cur,mem,regs,_,next⟩ :=
    row.miss atRow g batch empty (a.placed.window lo high) room left right
  have bound := (Heap.width h).2
  have addr := Lazy.frame_nat (j := j) (by omega)
  have keep (z : Word) (hz : z.toNat ≤ 0x100010 ∨ 0x104000 ≤ z.toNat) :
      u.getMem z = s.getMem z := by
    apply mem
    intro e
    have off : (24 : Word).toNat = 24 := rfl
    rw [e,BitVec.toNat_add_of_lt (by omega)] at hz
    omega
  have fixed : Alias29.U2752.LogHeads.Bucket.Site.Fixed s u := by
    intro z hz
    unfold Alias29.U2752.LogHeads.Bucket.Site.fixedAddr at hz
    exact keep z (by omega)
  have small := row.row.small
  refine ⟨u,run,pc,node,(regs _ (by decide)).trans root,(regs _ (by decide)).trans mode,
    (regs _ (by decide)).trans clear,regs .x3 (by decide),
    Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.readyStep ready regs (fun z hz => keep z (by omega)),
    fun z hz => (keep z (by omega)).trans (fr z hz),?_,?_,a.cursor lo high mem,?_,cur,mem,?_,?_,next⟩
  · exact (Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.frameSilent
      (fixed.framePool ((childLayout h).used_pool c))).cache cache
  · intro z hz
    exact keep z (by rcases hz with h|h|h|h|rfl|rfl <;> first | decide | omega)
  · rw [index,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rw [show drawIndex j (n+1) = peerIndex j n by unfold drawIndex peerIndex; omega,other]
    rfl
  · rw [show peerIndex j (n+1) = drawIndex j n by unfold drawIndex peerIndex; omega,draw]
    unfold count
    omega

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
