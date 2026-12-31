import SourceSelectedCertificate2752
import SourceEntryTriangle2752

/-! SourceLean2752.md, Triangular shifted entry scan in the Walk price. -/
namespace RetainPacked2752.LaneFold
set_option autoImplicit false

variable (q : Nat) (ledger : List (List Nat)) (T : Tables)

def scanPrice (fst : Bool) : Price :=
  fun inc _ w =>
    if q ≤ 28 then entryScan q w (twoCold q ledger T inc fst w)
    else lastPrice 16 q (shortLanes q ledger T) fst inc true w

theorem scanPrice_eq : scanPrice q ledger T = selectedPrice q ledger T := by
  funext fst inc seen w
  simp only [scanPrice, entryScan_eq, selectedPrice]

#print axioms scanPrice_eq
end RetainPacked2752.LaneFold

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
open RetainBatch2752 (value)

def scanUnion (q : Nat) (ledger : List (List Nat)) (T : Tables)
    (w : Fin 3 → Nat) (s : Fin 3 → Config) :=
  let F := LaneFold.scanPrice q ledger T
  value (priceAt (unseen (F true))) (collectThree w (fun i => incomingSeven (s i))) +
    value (priceAt (F false)) (collectThree w (fun i => adaptiveSeven (s i)))

theorem scanUnion_eq (q : Nat) (ledger : List (List Nat)) (T : Tables)
    (w : Fin 3 → Nat) (s : Fin 3 → Config) :
    scanUnion q ledger T w s = selectedUnion q ledger T w s := by
  simp only [scanUnion, selectedUnion, LaneFold.scanPrice_eq]

#print axioms scanUnion_eq

def scanWidths (t : Fin 28) :=
  SourceTriple2752.check (firstLimit t 0) (firstLimit t 1) (firstLimit t 2)
    (scanUnion (t.val+1) sixRows (tables (t.val+1)) (protectedWeights (threeBase t))
      (setup (sourceCuts t) t))

def scanRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide (zeroNat t * 2^512 ≤ directLimit t * directDen t) else true) &&
  (if 6 ≤ t.val+1 then scanWidths t else true)

def scanCertificate := (List.finRange 28).all scanRow

theorem scan_eq : scanCertificate = selectedCertificate := by
  have h : scanRow = selectedRow := by
    funext t
    simp only [scanRow, scanWidths, scanUnion_eq, selectedRow, selectedWidths]
  rw [scanCertificate, h, selectedCertificate]

theorem scan_sound (h : scanCertificate = true) : DirectNumerators ∧ WalkNumerators :=
  selected_sound (scan_eq.symm.trans h)

#print axioms scan_eq
#print axioms scan_sound

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
