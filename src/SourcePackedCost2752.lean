import SourceSpanDigit2752
import SourceJointCost2752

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

def packedRear (K j b p l : ℕ) (W : ℕ → Mask → ℕ) : ℕ :=
  let read := fun v => spanDigit (raw q d m v K j b p) q (j+b) (K-j) p l (q-K-b-p-l)
  if 5 ≤ K ∨ 6 ≤ j+b then
    read ∅ (fun c => W c ∅) + read {0} (fun c => ∑ v ∈ univ.erase (∅ : Mask), W c v)
  else ∑ v, read v (fun c => W c v)

theorem packedRear_eq (K j b p l : ℕ) (W : ℕ → Mask → ℕ) :
    packedRear q d m K j b p l W = rearSum q d m K j b p l W := by
  rw [rearSum_eq]
  have reduce (c : ℕ) := (maskSum_eq q d m K j b p l c (W c)).symm
  simp only [reduce]
  simp only [maskSum,packedRear,spanDigit_eq _ q K j b p l,chargeAt]
  by_cases h : 5 ≤ K ∨ 6 ≤ j+b
  · simp only [if_pos h,Finset.sum_add_distrib]
  · simp only [if_neg h]
    rw [Finset.sum_comm]

def packedCost (x : FourCounts) : ℕ :=
  let (K,j,L,l) := x
  ∑ b ∈ range (L+1), L.choose b *
    if b < 26 then
      packedRear q d m K j b (L-b) l (fun c v => rearPeak E v j b c) *
        2^(278-cellShift q (K-j) (L-b))
    else 0

theorem packedCost_eq : packedCost E q d m = jointCost E q d m := by
  funext x
  rcases x with ⟨K,j,L,l⟩
  simp only [packedCost,jointCost,packedRear_eq]

def packedRead (P : Shelf) (u : ℕ) (xs : Batch FourCounts) :=
  ∑ z ∈ first d, value (packedCost E q d z) (fronts P u z xs)

theorem packedRead_eq (P : Shelf) (u : ℕ) (xs : Batch FourCounts) :
    packedRead E q d P u xs = jointRead P E u q d xs := by
  simp only [packedRead,packedCost_eq,jointRead]

#print axioms packedRear_eq
#print axioms packedCost_eq
#print axioms packedRead_eq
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
open Retain2752.FoldFees (columns packedRead packedRead_eq)

def packedNat (t : Fin 28) :=
  let xs := columns (t.val+1) (pooledEnd t)
  ∑ d : Fin 4, packedRead HistU16B8N1.catalogue (t.val+1) d shelf (Event.width 0) xs

theorem packedNat_eq (t : Fin 28) : packedNat t = jointNat t := by
  simp only [packedNat,packedRead_eq,jointNat]

def PackedChecks : Prop := ∀ t : Fin 28, 3 ≤ t.val+1 →
  packedNat t * 2^512 ≤ directLimit t * directDen t

theorem retain_packed (h : PackedChecks) (walk : WalkChecks) :
    (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000 := by
  refine retain_joint ?_ walk
  intro t ht
  rw [← packedNat_eq]
  exact h t ht

#print axioms packedNat_eq
#print axioms retain_packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
