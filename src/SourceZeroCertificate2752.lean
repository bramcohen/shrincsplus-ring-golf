import SourceZeroPeak2752
import SourceSliceCertificate2752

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

open RetainBatch2752 (adaptive adaptive_eq)

variable (u q : ℕ) (d : Fin 4) (m : Mask)

def zeroBatch (x : FourCounts) : Batch FourCounts :=
  let (k,n,L,l) := x
  if n < 26 then tabulateB (fun j =>
    emitB (k+n,j,L,l) (frontZero u m k n j)) (k+n+1)
  else []

def zeroCost (x : FourCounts) : ℕ :=
  let (K,j,L,l) := x
  ∑ b ∈ range (L+1), fastChoose L b *
    if b < 26 then
      foldRear q d m K j b (L-b) l (fun c v => rearZero v j b c) *
        2^(278-cellShift q (K-j) (L-b))
    else 0

def zeroFront (xs : Batch Marked) :=
  adaptive (countIndex 32) 20 (expand (zeroBatch u m) (wordColumns q xs))

theorem zeroBatch_eq : zeroBatch u m = sliceBatch shelf u m := by
  funext x
  rcases x with ⟨k,n,L,l⟩
  simp only [zeroBatch, sliceBatch, frontZero_eq]

theorem zeroCost_eq : zeroCost q d m = sliceCost HistU16B8N1.catalogue q d m := by
  funext x
  rcases x with ⟨K,j,L,l⟩
  simp only [zeroCost, sliceCost, rearZero_eq]

theorem zeroFront_eq : zeroFront u q m = sliceFront shelf u q m := by
  funext xs
  simp only [zeroFront, sliceFront, zeroBatch_eq]

#print axioms zeroBatch_eq
#print axioms zeroCost_eq
#print axioms zeroFront_eq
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
open RetainBatch2752 (Batch value adaptive)
open Retain2752.FoldFees (zeroCost zeroCost_eq zeroFront zeroFront_eq)

def zeroNat (t : Fin 28) :=
  let q := t.val+1
  ∑ d : Fin 4, ∑ z ∈ Seam.PhysicalSum.Bands.first d,
    value (zeroCost q d z)
      (zeroFront (Event.width 0) q z (sliceEnd t))

theorem zeroNat_eq (t : Fin 28) : zeroNat t = sliceNat t := by
  simp only [zeroNat, sliceNat, zeroCost_eq, zeroFront_eq]

def zeroPeakRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide (zeroNat t * 2^512 ≤ directLimit t * directDen t) else true) &&
  (if 6 ≤ t.val+1 then adaptiveWidths t else true)

def zeroPeakCertificate := (List.finRange 28).all zeroPeakRow

theorem zeroPeak_eq : zeroPeakCertificate = sliceCertificate := by
  have h : zeroPeakRow = sliceRow := by
    funext t
    simp only [zeroPeakRow, zeroNat_eq, sliceRow]
  rw [zeroPeakCertificate, h, sliceCertificate]

theorem zeroPeak_sound (h : zeroPeakCertificate = true) : DirectNumerators ∧ WalkNumerators :=
  slice_sound (zeroPeak_eq.symm.trans h)

#print axioms zeroNat_eq
#print axioms zeroPeak_eq
#print axioms zeroPeak_sound

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
