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

theorem Frames.resume (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0) (clear : s.getReg .x26 = 0)
    (pc : s.pc = l.seek) (ptr : s.getReg .x4 = framePtr j)
    (paused : Paused h lists v s c j)
    (eq : lists j = ((disc (sameTag (rowTag h j)) (lists (2*j)) (lists (2*j+1))
      (stopStep (lists (2*j)) (lists (2*j+1)))).take ((childLayout h).cap j)).map
      (joinValue g (joinHeader h.value.toNat j.log2 j) pos))
    (live : c j < (lists j).length)
    (left : Lazy.LabelList v (2*j) (lists (2*j)))
    (right : Lazy.LabelList v (2*j+1) (lists (2*j+1)))
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK g entry s) :
    (∃ t x zs, Prefix SignerLog.image g ownerStop s t 18 ∧ t.pc = l.seek ∧
      t.getReg .x4 = framePtr (2*j) ∧ t.getReg .x6 = 0x101040 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x26 = 0 ∧ ChildReady t ∧ Frozen entry t ∧
      CacheOK g entry t ∧ Frames h t c v ∧ TopSeek.Kept s t ∧
      c j = 0 ∧ c (2*j) = 0 ∧ c (2*j+1) = 0 ∧
      (word t (framePtr j) 24).toNat = 0 ∧ word t (framePtr j) 28 = 0 ∧
      Batch (rowTag h j) (lists (2*j)) (lists (2*j+1)) (c j) 0 x zs ∧
      ScanSuffix v j 0 0 x zs) ∨
    (∃ t n k x zs, Prefix SignerLog.image g ownerStop s t 15 ∧
      AtRow (siteHeight l) s t j n k ∧ (word s (framePtr j) 24).toNat = n ∧
      c (drawIndex j n) = n/2+1 ∧ c (peerIndex j n) = count n ∧
      Batch (rowTag h j) (lists (2*j)) (lists (2*j+1)) (c j) n x zs ∧
      ScanSuffix v j n k x zs ∧ SavedIndex (childLayout h) s j n k) := by
  have len := live
  rw [eq,List.length_map,List.length_take] at len
  have room := (lt_min_iff.mp len).1
  rcases paused with ⟨zero,step,cur,draw,other⟩|⟨_,n,k,x,zs,saved,draw,other,_,suffix,next⟩
  · have small : (word s (framePtr j) 24).toNat = 0 := by rw [step]; rfl
    obtain ⟨t,run,next,node,r,m,f,rt,ft,ct,frames,keep⟩ :=
      a.seekFresh lo hi root mode clear pc ptr small cur room ready fr cache
    have below := (lt_min_iff.mp len).2
    have positive : 0 < emitHalfStep (sameTag (rowTag h j)) (lists (2*j)) (lists (2*j+1)) (c j+1) := by
      have bound := le_disc_emitHalfStep _ _ _ (m := c j+1) below
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad] at bound
      change c j+1 ≤ 0 at bound
      omega
    obtain ⟨x,zs,batch,suffix⟩ := ScanSuffix.fresh left right below
      (by rw [zero,emitHalfStep_zero]) positive
    left
    refine ⟨t,x,zs,run,next,node,r,m,f,rt,ft,ct,frames,keep,zero,draw,other,?_,?_,batch,suffix⟩
    · rw [word,MachineState.getMem,keep.mem]; exact small
    · rw [word,MachineState.getMem,keep.mem]; exact cur
  · obtain ⟨t,run,row⟩ := a.seekSaved (g := g) lo hi root mode pc ptr saved draw other suffix room
    exact .inr ⟨t,n,k,x,zs,run,row,saved.step,draw,other,next live,suffix,saved⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
