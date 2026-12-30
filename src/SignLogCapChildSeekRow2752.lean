import SignLogCapChildFrameScan2752
import SignLogCapChildSeekTip2752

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

theorem Frames.seekFresh (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0) (clear : s.getReg .x26 = 0)
    (pc : s.pc = l.seek) (ptr : s.getReg .x4 = framePtr j)
    (step : (word s (framePtr j) 24).toNat = n) (fresh : word s (framePtr j) 28 = 0)
    (room : c j < (childLayout h).cap j)
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK g entry s) :
    ∃ t, Prefix SignerLog.image g ownerStop s t 18 ∧ t.pc = l.seek ∧
      t.getReg .x4 = framePtr (drawIndex j n) ∧ t.getReg .x6 = 0x101040 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x26 = 0 ∧ ChildReady t ∧ Frozen entry t ∧
      CacheOK g entry t ∧ Frames h t c v ∧ TopSeek.Kept s t := by
  have high : j < 2*h.count := by omega
  have cell := a.placed.cells j (by omega) high
  have parent := cell.localParent lo hi root mode step
  obtain ⟨t,run,next,node,keep⟩ :=
    parent.descendLog g lo pc ptr ((a.placed.window lo high).room room) fresh
  obtain ⟨frames,rt,ft,ct⟩ := a.kept keep ready fr cache
  exact ⟨t,run,next,node,(keep.regs _ (by decide)).trans root,
    (keep.regs _ (by decide)).trans mode,(keep.regs _ (by decide)).trans clear,
    rt,ft,ct,frames,keep⟩

theorem Frames.seekSaved (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0)
    (pc : s.pc = l.seek) (ptr : s.getReg .x4 = framePtr j)
    (saved : SavedIndex (childLayout h) s j n k)
    (draw : c (drawIndex j n) = n/2+1) (other : c (peerIndex j n) = count n)
    (suffix : ScanSuffix v j n k x zs) (room : c j < (childLayout h).cap j) :
    ∃ t, Prefix SignerLog.image g ownerStop s t 15 ∧ AtRow (siteHeight l) s t j n k :=
  (a.scanData lo hi root mode saved.step draw other suffix).pending saved g pc ptr
    (a.placed.window lo (by omega)) room

theorem Frames.back (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0)
    (pc : s.pc = TopSeek.loc l.seek 18) (ptr : s.getReg .x4 = framePtr (drawIndex j n))
    (step : (word s (framePtr j) 24).toNat = n) :
    ∃ t, Prefix SignerLog.image g ownerStop s t 6 ∧ AtRow (siteHeight l) s t j n 0 := by
  have parent := (a.placed.cells j (by omega) (by omega)).localParent lo hi root mode step
  have child := a.placed.cells (drawIndex j n) (by unfold drawIndex; omega)
    (by unfold drawIndex; omega)
  exact child.backToRow parent g pc ptr

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
