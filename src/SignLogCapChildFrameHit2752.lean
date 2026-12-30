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

theorem innerDepth (lo : 2 ≤ j) (hi : j < h.count) :
    j.log2 < h.value.toNat ∧ 2^j.log2 ≤ j ∧ j < 2*2^j.log2 := by
  have first := Nat.log2_self_le (by omega : j ≠ 0)
  have last := ((Nat.log2_eq_iff (by omega : j ≠ 0)).mp rfl).2
  rw [pow_succ,Nat.mul_comm] at last
  refine ⟨?_,first,last⟩
  by_contra! bad
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) bad
  unfold Height.count at hi
  omega

theorem Frames.hit (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0) (clear : s.getReg .x26 = 0)
    (step : (word s (framePtr j) 24).toNat = n)
    (draw : c (drawIndex j n) = n/2+1) (other : c (peerIndex j n) = count n)
    (suffix : ScanSuffix v j n k x zs) (atRow : AtRow (siteHeight l) s t j n k)
    (modEq : rowModulus (moduli h) 1 j = m) (batch : Batch m us vs (c j) n x zs)
    (eq : result = ((disc (sameTag m) us vs (stopStep us vs)).take ((childLayout h).cap j)).map
      (joinValue g (joinHeader h.value.toNat j.log2 j) pos))
    (live : c j < result.length) (head : zs.filter (sameTag m x) = y :: rest)
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK g entry s)
    (position : s.getMem 0x2008 = pos) :
    ∃ u r, r < zs.length ∧ Prefix SignerLog.image g ownerStop t u (4*r+22) ∧
      u.pc = TopSeek.loc l.seek 90 ∧ u.getReg .x4 = framePtr j ∧
      u.getReg .x6 = 0x101040 ∧ u.getReg .x7 = 0 ∧ u.getReg .x26 = 0 ∧ u.getReg .x3 = s.getReg .x3 ∧
      ChildReady u ∧ Frozen entry u ∧ CacheOK g entry u ∧ ControlMemory s u ∧
      Frames h u c v ∧ SavedIndex (childLayout h) u j n (k+r+1) ∧
      Held ((childLayout h).used c) u (remaining h j-1) (u.getReg .x17) ∧
      Held ((childLayout h).used c) u (remaining h j-1) (u.getReg .x18) ∧
      Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.decoded (g (request u)) = result[c j] ∧
      emitHalfStep (sameTag m) us vs (c j+1) = n+1 ∧
      ScanSuffix v j n (k+r+1) x (zs.drop (r+1)) ∧
      (c j+1 < result.length → Batch m us vs (c j+1) n x (zs.drop (r+1))) ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) := by
  have row := a.scanData lo hi root mode step draw other suffix
  rw [modEq] at row
  obtain ⟨height,first,last⟩ := innerDepth lo hi
  obtain ⟨u,r,hr,_,run,pc,node,index,cur,ru,fu,cu,ctrl,left,right,mem,regs,reply,atStep,_,tail,next⟩ :=
    row.hit atRow g batch eq live head ready fr cache (a.fields.header _ _ height first last) position
  exact ⟨u,r,hr,run,pc,node,(regs _ (by decide)).trans root,(regs _ (by decide)).trans mode,
    (regs _ (by decide)).trans clear,regs .x3 (by decide),ru,fu,cu,ctrl,a.cursor lo (by omega) mem,
    row.save index cur,left,right,reply,atStep,tail,next,mem⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
