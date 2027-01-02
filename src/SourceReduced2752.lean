import SourceShortSpan2752
import SourceShiftCertificate2752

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

def reducedRear (K j b p l : ℕ) (W : ℕ → Mask → ℕ) : ℕ :=
  let read := fun v => shortCost (raw q d m v K j b p) q (j+b) (K-j) p l (q-K-b-p-l)
  if 5 ≤ K ∨ 6 ≤ j+b then
    read ∅ (fun c => W c ∅) + read {0} (fun c => ∑ v ∈ univ.erase (∅ : Mask), W c v)
  else ∑ v, read v (fun c => W c v)

theorem reducedRear_eq (K j b p l : ℕ) (W : ℕ → Mask → ℕ) :
    reducedRear q d m K j b p l W = packedRear q d m K j b p l W := by
  simp only [reducedRear, packedRear, shortCost_eq _ q K j b p l]

def reducedCost (x : FourCounts) : ℕ :=
  let (K,j,L,l) := x
  ∑ b ∈ range (L+1), L.choose b *
    if b < 26 then
      reducedRear q d m K j b (L-b) l (fun c v => rearPeak E v j b c) *
        2^(278-cellShift q (K-j) (L-b))
    else 0

theorem reducedCost_eq : reducedCost E q d m = packedCost E q d m := by
  funext x
  rcases x with ⟨K,j,L,l⟩
  simp only [reducedCost, packedCost, reducedRear_eq]

#print axioms reducedRear_eq
#print axioms reducedCost_eq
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
open Retain2752.FoldFees (columns reducedCost reducedCost_eq fronts packedRead)
open RetainBatch2752 (value)

def reducedNat (t : Fin 28) :=
  let q := t.val+1
  let xs := columns q (pooledEnd t)
  ∑ d : Fin 4, ∑ z ∈ first d,
    value (reducedCost HistU16B8N1.catalogue q d z) (fronts shelf (Event.width 0) z xs)

theorem reducedNat_eq (t : Fin 28) : reducedNat t = packedNat t := by
  simp only [reducedNat, reducedCost_eq, packedNat, packedRead]

def reducedRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide (reducedNat t * 2^512 ≤ directLimit t * directDen t) else true) &&
  (if 6 ≤ t.val+1 then shiftWidths t else true)

def reducedCertificate := (List.finRange 28).all reducedRow

theorem reduced_eq : reducedCertificate = numeratorCertificate := by
  have h : reducedRow = shiftRow := by
    funext t
    simp only [reducedRow, reducedNat_eq, shiftRow]
  rw [reducedCertificate, h, ← shiftCertificate_eq, shiftCertificate]

theorem reduced_sound (h : reducedCertificate = true) : DirectNumerators ∧ WalkNumerators :=
  certificate_sound (reduced_eq.symm.trans h)

#print axioms reducedNat_eq
#print axioms reduced_eq
#print axioms reduced_sound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
