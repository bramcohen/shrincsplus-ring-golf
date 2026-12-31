import SourceCertificate2752
import SourceShiftBlock2752

/-! SourceLean2752.md, Shifted all-width evaluator. -/
namespace RetainPacked2752.Content
open RetainBatch2752 Pool
set_option autoImplicit false

def shiftUnion (q : Nat) (ledger : List (List Nat)) (T : Tables)
    (w : Fin 3 → Nat) (s : Fin 3 → Config) :=
  let F := tailPrice q ledger T
  value (priceAt (unseen (F true))) (unionThree w (fun i => incomingSeven (s i))) +
    value (priceAt (F false)) (unionThree w (fun i => runShift (s i) 7))

theorem shiftUnion_eq (q : Nat) (ledger : List (List Nat)) (T : Tables)
    (w : Fin 3 → Nat) (s : Fin 3 → Config) :
    shiftUnion q ledger T w s = unionScore q ledger T w s := by
  simp only [shiftUnion, unionScore, runShift_eq]

#print axioms shiftUnion_eq
end RetainPacked2752.Content

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open Radius.Reuse.Later.Walk2752
open Radius.Reuse.Later.Walk2752.Source2752
open Terminal (sixRows tables)
open RetainPacked2752.Content (shiftUnion shiftUnion_eq)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

def shiftWidths (t : Fin 28) :=
  SourceTriple2752.check (firstLimit t 0) (firstLimit t 1) (firstLimit t 2)
    (shiftUnion (t.val+1) sixRows (tables (t.val+1)) (protectedWeights (threeBase t))
      (setup (sourceCuts t) t))

def shiftRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide (packedNat t * 2^512 ≤ directLimit t * directDen t) else true) &&
  (if 6 ≤ t.val+1 then shiftWidths t else true)

def shiftCertificate := (List.finRange 28).all shiftRow

theorem shiftRow_eq : shiftRow = numeratorRow := by
  funext t
  simp only [shiftRow, shiftWidths, shiftUnion_eq, numeratorRow, checkWidths, separateWalk]

theorem shiftCertificate_eq : shiftCertificate = numeratorCertificate := by
  rw [shiftCertificate, shiftRow_eq, numeratorCertificate]

theorem shift_sound (h : shiftCertificate = true) : DirectNumerators ∧ WalkNumerators :=
  certificate_sound (shiftCertificate_eq.symm.trans h)

#print axioms shiftRow_eq
#print axioms shiftCertificate_eq
#print axioms shift_sound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
