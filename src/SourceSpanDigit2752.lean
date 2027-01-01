import SourceWidePanel2752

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

open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic (packed_digit)

def feeRead (F : RawFee) (q a p r : ℕ) :=
  ∑ s ∈ range (a+1), a.descFactorial s * 4^(a-s) *
    (4*r+8)^(a-s) * seriesRead q (gridRow F p s) r

def weightRead (h D : ℕ) (W : ℕ → ℕ) (r : ℕ) :=
  ∑ c ∈ range (h+1), W c * 8^c * (8*r+8)^(h-c) *
    seriesRead D (fun i => priceTick c (D-i)) r

def spanRead (F : RawFee) (q h a p l T : ℕ) (W : ℕ → ℕ) (r : ℕ) :=
  weightRead h (q+h+a+l+T) W r *
    ((4*r+8)^l * (r+8)^T * feeRead F q a p r)

theorem spanRead_eq (F : RawFee) (q h a p l T : ℕ) (W : ℕ → ℕ) (r : ℕ) :
    (spanPoly F q h a p l T W).eval r = spanRead F q h a p l T W r := by
  rw [spanRead,weightRead,Finset.sum_mul]
  simp only [spanPoly,widePanel,eval_finsetSum,eval_mul,eval_C,series_eval,
    backwards,seriesRead_eq,feeRead,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s _ => ?_
  rw [pow_add _ (a-s) l]
  ring

def spanDigit (F : RawFee) (q h a p l T : ℕ) (W : ℕ → ℕ) :=
  let R := spanRead F q h a p l T W 1 + 1
  spanRead F q h a p l T W R / R^(q+h+a+l+T) % R

theorem spanDigit_eq (F : RawFee) (q K j b p l : ℕ) (W : ℕ → ℕ) :
    spanDigit F q (j+b) (K-j) p l (q-K-b-p-l) W =
      ∑ c ∈ range (j+b+1), W c * cellNat F q K j b c p l := by
  rw [← spanIndex]
  have h := packed_digit (q+(j+b)+(K-j)+l+(q-K-b-p-l)) _
    (spanPoly F q (j+b) (K-j) p l (q-K-b-p-l) W) (Nat.lt_succ_self _)
  simp only [spanRead_eq] at h
  exact h

#print axioms spanRead_eq
#print axioms spanDigit_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
