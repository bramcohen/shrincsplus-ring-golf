import SourceThermalDigit2752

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

open PhysicalSum.ChainRim.Duty.LatePair.Joint (seriesTo seriesToCoeff)

def gridRow (F : RawFee) (p s y : ℕ) :=
  feeGrid (F s y).1 ((F s y).2+11*p) (bits s p y)

def widePanel (F : RawFee) (q h a p l T D c s : ℕ) :=
  Polynomial.C (8^c * a.descFactorial s * 4^(a-s)) *
    (seriesTo q (gridRow F p s) *
      thermalSeries (h-c) (a-s+l) T (backwards c D))

theorem wideIndex (F : RawFee) (q h a p l T D c s : ℕ)
    (hd : q+h+a+l+T ≤ D) :
    (widePanel F q h a p l T D c s).coeff D =
      ∑ y ∈ range (q+1), a.descFactorial s *
        (gridRow F p s y * contracted c y (h-c) (a-s+l) T * 8^c * 4^(a-s)) := by
  rw [widePanel,coeff_C_mul,peel _ _ _ _ (by omega),Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [mem_range] at hy
  rw [thermalIndex _ _ _ _ _ _ (by omega)]
  ring

def spanPoly (F : RawFee) (q h a p l T : ℕ) (W : ℕ → ℕ) :=
  ∑ c ∈ range (h+1), Polynomial.C (W c) *
    ∑ s ∈ range (a+1), widePanel F q h a p l T (q+h+a+l+T) c s

theorem spanIndex (F : RawFee) (q K j b p l : ℕ) (W : ℕ → ℕ) :
    (spanPoly F q (j+b) (K-j) p l (q-K-b-p-l) W).coeff
        (q+(j+b)+(K-j)+l+(q-K-b-p-l)) =
      ∑ c ∈ range (j+b+1), W c * cellNat F q K j b c p l := by
  simp only [spanPoly,finsetSum_coeff,coeff_C_mul,wideIndex _ _ _ _ _ _ _ _ _ _ le_rfl,
    cellNat,gridRow]

#print axioms wideIndex
#print axioms spanIndex
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
