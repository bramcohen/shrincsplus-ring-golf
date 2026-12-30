import SourceColumns2752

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

def frontBatch (x : FourCounts) : Batch FourCounts :=
  let (k,n,L,l) := x
  if n < 26 then tabulateB (fun j =>
    emitB (k+n,j,L,l) (frontPeak P u m k n j)) (k+n+1)
  else []

def rearCost (x : FourCounts) : ℕ :=
  let (K,j,L,l) := x
  ∑ b ∈ range (L+1), L.choose b *
    if b < 26 then
      ∑ c ∈ range (j+b+1), ∑ v, rearPeak E v j b c *
        cellNat (raw q d m v K j b (L-b)) q K j b c (L-b) l *
        2^(278-cellShift q (K-j) (L-b))
    else 0

theorem frontBatch_eq (x : FourCounts) :
    value (rearCost E q d m) (frontBatch P u m x) =
      columnCost P E u q d m x := by
  rcases x with ⟨k,n,L,l⟩
  by_cases hn : n < 26
  · simp only [frontBatch,if_pos hn,tabulateB_eq,emitB_eq,rearCost,columnCost,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b < 26
    · simp only [billNat,if_pos hb,if_pos (And.intro hn hb),Finset.mul_sum,
        mul_assoc,mul_left_comm,mul_comm]
    · simp [billNat,hb]
  · simp [frontBatch,hn,value,columnCost,billNat]

def fronts (xs : Batch FourCounts) :=
  RetainBatch2752.radix (countIndex 32) 20 (expand (frontBatch P u m) xs)

theorem fronts_eq (xs : Batch Marked) :
    (∑ z ∈ first d, value (rearCost E q d z) (fronts P u z (columns q xs))) =
      value (terminalNat P E u q d) xs := by
  rw [← columns_eq]
  simp only [fronts,radix_eq,expand_eq,frontBatch_eq]

#print axioms frontBatch_eq
#print axioms fronts_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
