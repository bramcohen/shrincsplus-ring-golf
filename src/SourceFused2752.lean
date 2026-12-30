import SourceReduced2752
import SourceHorner2752
import SourceFusedMove2752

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

def foldRear (K j b p l : ℕ) (W : ℕ → Mask → ℕ) : ℕ :=
  let read := fun v => hornerCost (raw q d m v K j b p) q (j+b) (K-j) p l (q-K-b-p-l)
  if 5 ≤ K ∨ 6 ≤ j+b then
    read ∅ (fun c => W c ∅) + read {0} (fun c => ∑ v ∈ univ.erase (∅ : Mask), W c v)
  else ∑ v, read v (fun c => W c v)

theorem foldRear_eq (K j b p l : ℕ) (W : ℕ → Mask → ℕ) :
    foldRear q d m K j b p l W = reducedRear q d m K j b p l W := by
  simp only [foldRear, reducedRear, hornerCost_eq]

def foldCost (x : FourCounts) : ℕ :=
  let (K,j,L,l) := x
  ∑ b ∈ range (L+1), L.choose b *
    if b < 26 then
      foldRear q d m K j b (L-b) l (fun c v => rearPeak E v j b c) *
        2^(278-cellShift q (K-j) (L-b))
    else 0

theorem foldCost_eq : foldCost E q d m = reducedCost E q d m := by
  funext x
  rcases x with ⟨K,j,L,l⟩
  simp only [foldCost, reducedCost, foldRear_eq]

#print axioms foldRear_eq
#print axioms foldCost_eq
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

def fusedStart (t : Fin 28) : Batch Marked :=
  let f := fun k i j => RetainBatch2752.scale (poolWeight t k i j) (fusedThree k (t.val+1))
  RetainBatch2752.radix stateCode 23 (f 0 1 2 ++ f 1 0 2 ++ f 2 0 1)

def fusedEnd (t : Fin 28) := fusedMove 0 (t.val+1) 4 (fusedStart t)

theorem fusedEnd_eq (t : Fin 28) (F : Marked → ℕ) :
    value F (fusedEnd t) = value F (pooledEnd t) := by
  rw [fusedEnd, pooledEnd, fusedMove_eq, move_eq]
  simp only [fusedStart, pooledStart, radix_eq, append_eq, scale_eq, fusedThree_eq]

def fusedNat (t : Fin 28) :=
  let q := t.val+1
  let xs := columns q (fusedEnd t)
  ∑ d : Fin 4, ∑ z ∈ Seam.PhysicalSum.Bands.first d,
    value (foldCost HistU16B8N1.catalogue q d z) (fronts shelf (Event.width 0) z xs)

theorem fusedNat_eq (t : Fin 28) : fusedNat t = reducedNat t := by
  have e (xs : Batch Marked) (d : Fin 4) :
      (∑ z ∈ Seam.PhysicalSum.Bands.first d,
        value (reducedCost HistU16B8N1.catalogue (t.val+1) d z)
          (fronts shelf (Event.width 0) z (columns (t.val+1) xs))) =
        value (terminalNat shelf HistU16B8N1.catalogue (Event.width 0) (t.val+1) d) xs := by
    simp only [reducedCost_eq, packedCost_eq, jointCost_eq, fronts_eq]
  simp only [fusedNat, foldCost_eq, reducedNat, e, fusedEnd_eq]

def fusedRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide (fusedNat t * 2^512 ≤ directLimit t * directDen t) else true) &&
  (if 6 ≤ t.val+1 then shiftWidths t else true)

def fusedCertificate := (List.finRange 28).all fusedRow

theorem fused_eq : fusedCertificate = reducedCertificate := by
  have h : fusedRow = reducedRow := by
    funext t
    simp only [fusedRow, fusedNat_eq, reducedRow]
  rw [fusedCertificate, h, reducedCertificate]

theorem fused_sound (h : fusedCertificate = true) : DirectNumerators ∧ WalkNumerators :=
  reduced_sound (fused_eq.symm.trans h)

#print axioms fusedEnd_eq
#print axioms fusedNat_eq
#print axioms fused_eq
#print axioms fused_sound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
