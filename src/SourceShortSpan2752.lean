import SourceTailConstant2752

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

def shortRead (h D : ℕ) (W : ℕ → ℕ) (r : ℕ) :=
  ∑ c ∈ (range (h+1)).filter (fun c => c < 6),
    if W c = 0 then 0 else W c * 8^c * (8*r+8)^(h-c) *
      seriesRead D (fun i => priceTick c (D-i)) r

theorem shortRead_eq (h D : ℕ) (W : ℕ → ℕ) (r : ℕ) :
    shortRead h D W r = weightRead h D (smallWeight W) r := by
  rw [shortRead, Finset.sum_filter, weightRead]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c < 6 <;> by_cases hz : W c = 0 <;> simp [smallWeight, hc, hz]

def shortSpan (F : RawFee) (q h a p l T : ℕ) (W : ℕ → ℕ) (r : ℕ) :=
  shortRead h (q+h+a+l+T) W r *
    ((4*r+8)^l * (r+8)^T * feeRead F q a p r)

theorem shortSpan_eq (F : RawFee) (q h a p l T : ℕ) (W : ℕ → ℕ) (r : ℕ) :
    (spanPoly F q h a p l T (smallWeight W)).eval r = shortSpan F q h a p l T W r := by
  rw [spanRead_eq, spanRead, shortSpan, shortRead_eq]

def shortDigit (F : RawFee) (q h a p l T : ℕ) (W : ℕ → ℕ) :=
  let f := shortSpan F q h a p l T W
  let d := (f 1).log2 + 1
  (f (2^d) >>> (d*(q+h+a+l+T))) % (2^d)

theorem shortDigit_eq (F : RawFee) (q h a p l T : ℕ) (W : ℕ → ℕ) :
    shortDigit F q h a p l T W = spanDigit F q h a p l T (smallWeight W) := by
  let P := spanPoly F q h a p l T (smallWeight W)
  let D := q+h+a+l+T
  have hb : P.eval 1 < 2^((P.eval 1).log2+1) := Nat.lt_log2_self
  have left := packed_digit D _ P hb
  have right := packed_digit D _ P (Nat.lt_succ_self _)
  unfold P at left right
  simp only [shortSpan_eq, ← pow_mul] at left
  simp only [spanRead_eq] at right
  simp only [shortDigit, Nat.shiftRight_eq_div_pow]
  exact left.trans right.symm

def shortCost (F : RawFee) (q h a p l T : ℕ) (W : ℕ → ℕ) :=
  let M := tailMass h W
  shortDigit F q h a p l T W +
    if M = 0 then 0 else M * tailConstant F q h a p l T

theorem shortCost_eq (F : RawFee) (q K j b p l : ℕ) (W : ℕ → ℕ) :
    shortCost F q (j+b) (K-j) p l (q-K-b-p-l) W =
    spanDigit F q (j+b) (K-j) p l (q-K-b-p-l) W := by
  rw [split_span F q K j b p l W]
  by_cases z : tailMass (j+b) W = 0 <;> simp [shortCost, shortDigit_eq, z]

#print axioms shortRead_eq
#print axioms shortSpan_eq
#print axioms shortDigit_eq
#print axioms shortCost_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
