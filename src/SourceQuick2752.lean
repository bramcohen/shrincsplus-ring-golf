import SourceAdaptiveMove2752
import SourceAdaptiveCertificate2752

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

def quickCost (x : FourCounts) : ℕ :=
  let (K,j,L,l) := x
  ∑ b ∈ range (L+1), fastChoose L b *
    if b < 26 then
      foldRear q d m K j b (L-b) l (fun c v => rearPeak E v j b c) *
        2^(278-cellShift q (K-j) (L-b))
    else 0

theorem quickCost_eq : quickCost E q d m = foldCost E q d m := by
  funext x
  rcases x with ⟨K,j,L,l⟩
  simp only [quickCost, foldCost, fastChoose_eq]

def quickFront (P : Shelf) (u : ℕ) (xs : Batch Marked) :=
  adaptive (countIndex 32) 20 (expand (frontBatch P u m) (fastColumns q xs))

theorem quickFront_eq (P : Shelf) (u : ℕ) (xs : Batch Marked) (F : FourCounts → ℕ) :
    value F (quickFront q m P u xs) = value F (fronts P u m (columns q xs)) := by
  rw [quickFront, fronts, adaptive_eq, radix_eq, expand_eq, expand_eq, fastColumns_eq]

#print axioms quickCost_eq
#print axioms quickFront_eq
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

def quickStart (t : Fin 28) : Batch Marked :=
  let f := fun k i j => RetainBatch2752.scale (poolWeight t k i j) (fastThree k (t.val+1))
  adaptive stateCode 23 (f 0 1 2 ++ f 1 0 2 ++ f 2 0 1)

def quickEnd (t : Fin 28) := fastMove 0 (t.val+1) 4 (quickStart t)

theorem quickEnd_eq (t : Fin 28) (F : Marked → ℕ) :
    value F (quickEnd t) = value F (fusedEnd t) := by
  rw [quickEnd, fusedEnd, fastMove_eq, fusedMove_eq]
  simp only [quickStart, fusedStart, adaptive_eq, radix_eq, append_eq, scale_eq, fastThree_eq]

def quickNat (t : Fin 28) :=
  let q := t.val+1
  ∑ d : Fin 4, ∑ z ∈ Seam.PhysicalSum.Bands.first d,
    value (quickCost HistU16B8N1.catalogue q d z)
      (quickFront q z shelf (Event.width 0) (quickEnd t))

theorem quickNat_eq (t : Fin 28) : quickNat t = fusedNat t := by
  simp only [quickNat, fusedNat, quickCost_eq, quickFront_eq, fronts, columns, radix_eq,
    RetainBatch2752.expand_eq, quickEnd_eq]

def quickRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide (quickNat t * 2^512 ≤ directLimit t * directDen t) else true) &&
  (if 6 ≤ t.val+1 then adaptiveWidths t else true)

def quickCertificate := (List.finRange 28).all quickRow

theorem quick_eq : quickCertificate = adaptiveCertificate := by
  have h : quickRow = adaptiveRow := by
    funext t
    simp only [quickRow, quickNat_eq, adaptiveRow]
  rw [quickCertificate, h, adaptiveCertificate]

theorem quick_sound (h : quickCertificate = true) : DirectNumerators ∧ WalkNumerators :=
  adaptive_sound (quick_eq.symm.trans h)

#print axioms quickEnd_eq
#print axioms quickNat_eq
#print axioms quick_eq
#print axioms quick_sound

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
