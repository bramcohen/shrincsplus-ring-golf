import SourceZeroCertificate2752
import SourceTwoCold2752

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
open RetainPacked2752.WideRow RetainBatch2752 (value)

def selectedUnion (q : Nat) (ledger : List (List Nat)) (T : Tables)
    (w : Fin 3 → Nat) (s : Fin 3 → Config) :=
  let F := LaneFold.selectedPrice q ledger T
  value (priceAt (unseen (F true))) (collectThree w (fun i => incomingSeven (s i))) +
    value (priceAt (F false)) (collectThree w (fun i => adaptiveSeven (s i)))

theorem selectedUnion_eq (q : Nat) (ledger : List (List Nat)) (T : Tables)
    (w : Fin 3 → Nat) (s : Fin 3 → Config) :
    selectedUnion q ledger T w s = adaptiveUnion q ledger T w s := by
  simp only [selectedUnion, adaptiveUnion, LaneFold.selectedPrice_eq]

#print axioms selectedUnion_eq

def selectedWidths (t : Fin 28) :=
  SourceTriple2752.check (firstLimit t 0) (firstLimit t 1) (firstLimit t 2)
    (selectedUnion (t.val+1) sixRows (tables (t.val+1)) (protectedWeights (threeBase t))
      (setup (sourceCuts t) t))

def selectedRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide (zeroNat t * 2^512 ≤ directLimit t * directDen t) else true) &&
  (if 6 ≤ t.val+1 then selectedWidths t else true)

def selectedCertificate := (List.finRange 28).all selectedRow

theorem selected_eq : selectedCertificate = zeroPeakCertificate := by
  have h : selectedRow = zeroPeakRow := by
    funext t
    simp only [selectedRow, selectedWidths, selectedUnion_eq, zeroPeakRow, adaptiveWidths]
  rw [selectedCertificate, h, zeroPeakCertificate]

theorem selected_sound (h : selectedCertificate = true) : DirectNumerators ∧ WalkNumerators :=
  zeroPeak_sound (selected_eq.symm.trans h)

#print axioms selected_eq
#print axioms selected_sound

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
