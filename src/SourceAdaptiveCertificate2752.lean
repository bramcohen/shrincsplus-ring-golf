import SourceCentral2752
import SourceAdaptiveRun2752

/-! SourceLean2752.md, Adaptive grouping in the all-load check. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open Radius.Reuse.Later.Walk2752
open Radius.Reuse.Later.Walk2752.Source2752
open Terminal (sixRows tables)
open RetainPacked2752.Content (shiftUnion shiftUnion_eq)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

open RetainPacked2752.LaneFold (laneUnion laneUnion_eq)

open RetainPacked2752 RetainPacked2752.Content RetainPacked2752.Pool
open RetainPacked2752.WideRow
open RetainBatch2752 (value)

def adaptiveSeven (s : Config) :=
  if s.u ≤ 64 ∧ s.q ≤ 28 then fastRun s 7 else runShift s 7

theorem adaptiveSeven_eq (s : Config) (F : Price) :
    value (priceAt F) (adaptiveSeven s) = value (priceAt F) (runShift s 7) := by
  unfold adaptiveSeven
  split
  next h => exact fastRun_eq s h.1 h.2 7 (by decide) F
  next => rfl

open RetainBatch2752 (adaptive adaptive_eq append_eq scale scale_eq Batch)

def collectThree (w : Fin 3 → Nat) (xs : Fin 3 → Batch Output) :=
  adaptive stateIndex 27 (scale (w 0) (xs 0) ++ scale (w 1) (xs 1) ++ scale (w 2) (xs 2))

theorem collectThree_eq (w : Fin 3 → Nat) (xs : Fin 3 → Batch Output) (F : Price) :
    value (priceAt F) (collectThree w xs) =
      w 0 * value (priceAt F) (xs 0) + w 1 * value (priceAt F) (xs 1) +
      w 2 * value (priceAt F) (xs 2) := by
  simp only [collectThree, adaptive_eq, append_eq, scale_eq]

#print axioms collectThree_eq

def adaptiveUnion (q : Nat) (ledger : List (List Nat)) (T : Tables)
    (w : Fin 3 → Nat) (s : Fin 3 → Config) :=
  let F := lastPrice 16 q (LaneFold.shortLanes q ledger T)
  value (priceAt (unseen (F true))) (collectThree w (fun i => incomingSeven (s i))) +
    value (priceAt (F false)) (collectThree w (fun i => adaptiveSeven (s i)))

theorem adaptiveUnion_eq (q : Nat) (ledger : List (List Nat)) (T : Tables)
    (w : Fin 3 → Nat) (s : Fin 3 → Config) :
    adaptiveUnion q ledger T w s = laneUnion q ledger T w s := by
  simp only [adaptiveUnion, laneUnion, collectThree_eq, unionThree_eq, adaptiveSeven_eq]

#print axioms adaptiveSeven_eq
#print axioms adaptiveUnion_eq

def adaptiveWidths (t : Fin 28) :=
  SourceTriple2752.check (firstLimit t 0) (firstLimit t 1) (firstLimit t 2)
    (adaptiveUnion (t.val+1) sixRows (tables (t.val+1)) (protectedWeights (threeBase t))
      (setup (sourceCuts t) t))

def adaptiveRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide (fusedNat t * 2^512 ≤ directLimit t * directDen t) else true) &&
  (if 6 ≤ t.val+1 then adaptiveWidths t else true)

def adaptiveCertificate := (List.finRange 28).all adaptiveRow

theorem adaptiveCertificate_eq : adaptiveCertificate = centralCertificate := by
  have h : adaptiveRow = centralRow := by
    funext t
    simp only [adaptiveRow, centralRow, adaptiveWidths, adaptiveUnion_eq, centralWidths]
  rw [adaptiveCertificate, h, centralCertificate]

theorem adaptive_sound (h : adaptiveCertificate = true) : DirectNumerators ∧ WalkNumerators :=
  central_sound (adaptiveCertificate_eq.symm.trans h)

#print axioms adaptiveCertificate_eq
#print axioms adaptive_sound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
