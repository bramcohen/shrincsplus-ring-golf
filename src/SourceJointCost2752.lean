import SourceRearMasks2752
import SourcePool2752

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

variable (P : Shelf) (E : Catalogue) (u q : ℕ) (d : Fin 4) (m : Mask)

def jointCost (x : FourCounts) : ℕ :=
  let (K,j,L,l) := x
  ∑ b ∈ range (L+1), L.choose b *
    if b < 26 then
      rearSum q d m K j b (L-b) l (fun c v => rearPeak E v j b c) *
        2^(278-cellShift q (K-j) (L-b))
    else 0

theorem jointCost_eq : jointCost E q d m = rearCost E q d m := by
  funext x
  rcases x with ⟨K,j,L,l⟩
  simp only [jointCost,rearCost,rearSum_eq,chargeAt,Finset.sum_mul]

def jointRead (xs : Batch FourCounts) :=
  ∑ z ∈ first d, value (jointCost E q d z) (fronts P u z xs)

theorem jointRead_eq (xs : Batch Marked) :
    jointRead P E u q d (columns q xs) = value (terminalNat P E u q d) xs := by
  simp only [jointRead,jointCost_eq,fronts_eq]

#print axioms jointCost_eq
#print axioms jointRead_eq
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
open Retain2752.FoldFees (columns jointRead jointRead_eq)

def jointNat (t : Fin 28) :=
  let xs := columns (t.val+1) (pooledEnd t)
  ∑ d : Fin 4, jointRead shelf HistU16B8N1.catalogue (Event.width 0) (t.val+1) d xs

theorem jointNat_eq (t : Fin 28) : jointNat t = pooledNat t := by
  simp only [jointNat,jointRead_eq,pooledNat,pooledRead]

def JointChecks : Prop := ∀ t : Fin 28, 3 ≤ t.val+1 →
  jointNat t * 2^512 ≤ directLimit t * directDen t

theorem retain_joint (h : JointChecks) (walk : WalkChecks) :
    (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000 := by
  refine retain_pooled ?_ walk
  intro t ht
  rw [← jointNat_eq]
  exact h t ht

#print axioms jointNat_eq
#print axioms retain_joint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
