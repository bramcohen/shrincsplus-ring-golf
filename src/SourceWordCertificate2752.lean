import SourceQuick2752
import SourceMixDigit2752

/-! SourceLean2752.md, Exact dyadic terminal path. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

namespace FoldFees
open RetainBatch2752 (Batch value append_eq expand expand_eq radix_eq)

variable (E : Catalogue) (q : ℕ) (d : Fin 4) (m : Mask)

open RetainBatch2752 (adaptive adaptive_eq)

def wordColumns (q : ℕ) (xs : Batch Marked) :=
  adaptive (countIndex 32) 20 (expand wordNext
    (adaptive (countIndex 2) 16 (expand (wordFirst q) xs)))

def wordFront (P : Shelf) (u : ℕ) (xs : Batch Marked) :=
  adaptive (countIndex 32) 20 (expand (frontBatch P u m) (wordColumns q xs))

theorem wordFront_eq : wordFront q m = quickFront q m := by
  funext P u xs
  simp only [wordFront, quickFront, wordColumns, fastColumns, wordFirst_eq, wordNext_eq]

#print axioms wordFront_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open Finset Contacts Cover Batch Paths
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Retain2752 (commonPairRow)
open Radius.Reuse.Later.Walk2752
open Radius.Reuse.Later.Walk2752.Source2752
open RetainRefinedCaps2752 (widthTicks)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Retain2752.FoldFees (fusedThree fusedThree_eq fusedMove fusedMove_eq stateCode move_eq columns foldCost foldCost_eq fronts reducedCost reducedCost_eq terminalNat packedCost_eq jointCost_eq fronts_eq)
open RetainBatch2752 (Batch value scale_eq append_eq radix_eq)

open Retain2752.FoldFees (fastThree fastThree_eq fastMove fastMove_eq quickFront quickFront_eq
  quickCost quickCost_eq)
open RetainBatch2752 (adaptive adaptive_eq)

open Retain2752.FoldFees (wordFront wordFront_eq)

def wordNat (t : Fin 28) :=
  let q := t.val+1
  ∑ d : Fin 4, ∑ z ∈ Seam.PhysicalSum.Bands.first d,
    value (quickCost HistU16B8N1.catalogue q d z)
      (wordFront q z shelf (Event.width 0) (quickEnd t))

theorem wordNat_eq (t : Fin 28) : wordNat t = quickNat t := by
  simp only [wordNat, quickNat, wordFront_eq]

def wordRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide (wordNat t * 2^512 ≤ directLimit t * directDen t) else true) &&
  (if 6 ≤ t.val+1 then adaptiveWidths t else true)

def wordCertificate := (List.finRange 28).all wordRow

theorem word_eq : wordCertificate = quickCertificate := by
  have h : wordRow = quickRow := by
    funext t
    simp only [wordRow, wordNat_eq, quickRow]
  rw [wordCertificate, h, quickCertificate]

theorem word_sound (h : wordCertificate = true) : DirectNumerators ∧ WalkNumerators :=
  quick_sound (word_eq.symm.trans h)

#print axioms wordNat_eq
#print axioms word_eq
#print axioms word_sound

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
