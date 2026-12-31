import SignLogCapChildResume2752
import SignLogCapChildLists2752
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

structure Reached (l : OwnerOffer.Tree) (h : Height) (lists : Nat → List RowLabel)
    (v : Nat → Nat → RowLabel) (s t : MachineState) (c : Nat → Nat)
    (j n k : Nat) (x : RowLabel) (zs : List RowLabel) : Prop where
  frames : Frames h s c v
  row : AtRow (siteHeight l) s t j n k
  data : ScanData (childLayout h) c (remaining h) (parentMod h) v s j n k
    (rowTag h j) (remaining h j - 1) x zs
  batch : Batch (rowTag h j) (lists (2*j)) (lists (2*j+1)) (c j) n x zs

theorem Frames.returnRow (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0)
    (pc : s.pc = TopSeek.loc l.seek 18) (ptr : s.getReg .x4 = framePtr (drawIndex j n))
    (step : (word s (framePtr j) 24).toNat = n)
    (draw : c (drawIndex j n) = n/2+1) (other : c (peerIndex j n) = count n)
    (suffix : ScanSuffix v j n 0 x zs)
    (batch : Batch (rowTag h j) (lists (2*j)) (lists (2*j+1)) (c j) n x zs) (g : Hash) :
    ∃ t, Prefix SignerLog.image g ownerStop s t 6 ∧ Reached l h lists v s t c j n 0 x zs := by
  obtain ⟨t,run,row⟩ := a.back (g := g) lo hi root mode pc ptr step
  exact ⟨t,run,a,row,a.scanData lo hi root mode step draw other suffix,batch⟩

theorem Frames.restartRow (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0) (clear : s.getReg .x26 = 0)
    (pc : s.pc = l.seek) (ptr : s.getReg .x4 = framePtr j)
    (paused : Paused h lists v s c j) (asked : 0 < c j)
    (model : Successful h g entry pos lists v) (live : c j < (lists j).length)
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK g entry s) :
    ∃ t n k x zs, Prefix SignerLog.image g ownerStop s t 15 ∧
      Reached l h lists v s t c j n k x zs := by
  rcases a.resume lo hi root mode clear pc ptr paused (model.join j lo hi) live
    (model.labels _ (by omega) (by omega)) (model.labels _ (by omega) (by omega)) ready fr cache with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,zero,_⟩|⟨t,n,k,x,zs,run,row,step,draw,peer,batch,suffix,_⟩
  · omega
  · exact ⟨t,n,k,x,zs,run,a,row,a.scanData lo hi root mode step draw peer suffix,batch⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
