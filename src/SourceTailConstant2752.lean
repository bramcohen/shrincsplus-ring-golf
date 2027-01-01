import SourcePackedCost2752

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

theorem series_zero (q : ℕ) (f : ℕ → ℕ) : seriesRead q f 0 = f 0 := by
  rw [seriesRead, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    rw [zero_pow hi, mul_zero]

def tailConstant (F : RawFee) (q h a p l T : ℕ) :=
  2^74 * 8^(h+l+T) * feeRead F q a p 0

theorem cell_constant (F : RawFee) (q K j b c p l : ℕ) (hc : 6 ≤ c) (hh : c ≤ j+b) :
    cellNat F q K j b c p l =
    tailConstant F q (j+b) (K-j) p l (q-K-b-p-l) := by
  rw [cellNat, tailConstant, feeRead, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [mul_assoc _ (contracted _ _ _ _ _) (8^c),
      pulseScaled _ _ _ _ _ hc hh, if_pos rfl, series_zero, mul_zero, zero_add]
    rw [show j+b+(K-j-s+l)+(q-K-b-p-l) = (j+b+l+(q-K-b-p-l))+(K-j-s) by omega,
        pow_add (8:ℕ) (j+b+l+(q-K-b-p-l)) (K-j-s)]
    unfold gridRow
    ring
  · intro y _ hy
    rw [mul_assoc _ (contracted _ _ _ _ _) (8^c),
      pulseScaled _ _ _ _ _ hc hh, if_neg hy]
    simp

def smallWeight (W : ℕ → ℕ) (c : ℕ) := if c < 6 then W c else 0

def tailMass (h : ℕ) (W : ℕ → ℕ) :=
  ∑ c ∈ (range (h+1)).filter (fun c => ¬ c < 6), W c

theorem split_span (F : RawFee) (q K j b p l : ℕ) (W : ℕ → ℕ) :
    spanDigit F q (j+b) (K-j) p l (q-K-b-p-l) W =
      spanDigit F q (j+b) (K-j) p l (q-K-b-p-l) (smallWeight W) +
      tailMass (j+b) W * tailConstant F q (j+b) (K-j) p l (q-K-b-p-l) := by
  rw [spanDigit_eq _ q K j b p l, spanDigit_eq _ q K j b p l, tailMass, Finset.sum_mul]
  conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not _ (fun c => c < 6)]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
  · simp only [Finset.sum_filter, smallWeight, ite_mul, zero_mul]
  · intro c h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    rw [cell_constant _ _ _ _ _ _ _ _ (Nat.le_of_not_gt h2)
      (Nat.lt_succ_iff.mp (mem_range.mp h1))]

#print axioms series_zero
#print axioms cell_constant
#print axioms split_span
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
