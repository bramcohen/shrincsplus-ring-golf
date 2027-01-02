import SourceSliceDirect2752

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
open RetainBatch2752 (Batch value adaptive)
open Retain2752.FoldFees (stateCode)
open Retain2752.FoldFees (sliceThree sliceThree_eq sliceMove sliceMove_eq sliceFront
  sliceFront_eq sliceCost sliceCost_eq)

def sliceStart (t : Fin 28) : Batch Marked :=
  let f := fun k i j => RetainBatch2752.scale (poolWeight t k i j) (sliceThree k (t.val+1))
  adaptive stateCode 23 (f 0 1 2 ++ f 1 0 2 ++ f 2 0 1)

def sliceEnd (t : Fin 28) := sliceMove 0 (t.val+1) 4 (sliceStart t)

theorem sliceEnd_eq (t : Fin 28) : sliceEnd t = quickEnd t := by
  simp only [sliceEnd, quickEnd, sliceMove_eq, sliceStart, quickStart, sliceThree_eq]

def sliceNat (t : Fin 28) :=
  let q := t.val+1
  ∑ d : Fin 4, ∑ z ∈ Seam.PhysicalSum.Bands.first d,
    value (sliceCost HistU16B8N1.catalogue q d z)
      (sliceFront shelf (Event.width 0) q z (sliceEnd t))

theorem sliceNat_eq (t : Fin 28) : sliceNat t = wordNat t := by
  simp only [sliceNat, wordNat, sliceCost_eq, sliceFront_eq, sliceEnd_eq]

#print axioms sliceEnd_eq
def sliceRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide (sliceNat t * 2^512 ≤ directLimit t * directDen t) else true) &&
  (if 6 ≤ t.val+1 then adaptiveWidths t else true)

def sliceCertificate := (List.finRange 28).all sliceRow

theorem slice_eq : sliceCertificate = wordCertificate := by
  have h : sliceRow = wordRow := by
    funext t
    simp only [sliceRow, sliceNat_eq, wordRow]
  rw [sliceCertificate, h, wordCertificate]

theorem slice_sound (h : sliceCertificate = true) : DirectNumerators ∧ WalkNumerators :=
  word_sound (slice_eq.symm.trans h)

#print axioms sliceNat_eq
#print axioms slice_eq
#print axioms slice_sound

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
