import SignLogCapChildSpent2752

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

/-! The local instruction charges for exhaustion, hit and tip. -/

theorem spent_tip (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (mem : ∀ i, 2 ≤ i → i < h.count → i ≠ j →
      t.getMem (framePtr i+24) = s.getMem (framePtr i+24)) :
    spent h t (bump c j) = spent h s c + (2800 + 7*c j) := by
  have low : 4 ≤ h.count := by cases h <;> decide
  have deep : 4 ≤ j := by omega
  apply spent_change (by omega) hi (fun i ne => by simp [bump,ne]) mem
  simp only [costAt,bump,if_true,if_neg (Nat.not_lt.mpr leaf),if_pos deep,
    Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl]
  omega

theorem spent_miss (lo : 2 ≤ j) (hi : j < h.count)
    (prior : tested h s j = completedBatches n + k) (seen : k ≤ count n)
    (step : (word t (framePtr j) 24).toNat = n+1) (empty : word t (framePtr j) 28 = 0)
    (mem : ∀ z, z ≠ framePtr j+24 → t.getMem z = s.getMem z) :
    spent h t c = spent h s c + 4*(count n-k) := by
  have := (Heap.width h).2
  refine spent_change lo (by omega) (fun _ _ => rfl)
    (fun i _ lt ne => mem _ (cursorApart (by omega : i < 128) (by omega) ne).2) ?_
  simp only [costAt,if_pos hi,prior,tested_zero (h := h) step empty,completedBatches_next]
  omega

theorem spent_join {r : Nat} (deep : 4 ≤ j) (hi : j < h.count)
    (prior : tested h s j = completedBatches n + k)
    (after : tested h t j = completedBatches n + (k+r+1))
    (mem : ∀ i, 2 ≤ i → i < h.count → i ≠ j →
      t.getMem (framePtr i+24) = s.getMem (framePtr i+24)) :
    spent h t (bump c j) = spent h s c + (800 + 7*c j + 4*(r+1)) := by
  refine spent_change (by omega) (by omega) (fun i ne => by simp [bump,ne]) mem ?_
  simp only [costAt,bump,if_true,if_pos hi,if_pos deep,prior,after,
    Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl]
  omega

theorem Frames.tested (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < h.count)
    (saved : SavedIndex (childLayout h) s j n k)
    (peer : c (peerIndex j n) = count n) (seen : k ≤ count n) :
    tested h s j = completedBatches n + k := by
  have low : 2 ≤ peerIndex j n := by unfold peerIndex; omega
  have high : peerIndex j n < 2*h.count := by unfold peerIndex; omega
  exact tested_saved saved (a.placed.window low high).endEq (peer.symm ▸ seen)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
