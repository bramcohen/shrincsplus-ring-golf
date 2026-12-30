import SourceContraction2752
import SourceFeePrices2752

/-! SourceLean2752.md, Exact integer contraction before polynomial packing. -/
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

abbrev RawFee := ℕ → ℕ → ℕ × ℕ

def cellNat (F : RawFee) (q K j b c p l : ℕ) : ℕ :=
  ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    (K-j).descFactorial s *
      (feeGrid (F s y).1 ((F s y).2+11*p) (bits s p y) *
        contracted c y (j+b-c) (K-j-s+l) (q-K-b-p-l) * 8^c * 4^(K-j-s))

def cellRat (F : RawFee) (q K j b c p l : ℕ) : ℚ :=
  ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    ((K-j).descFactorial s : ℚ) * restored (F s y).1 (F s y).2 s p y *
      thermalGrid q K j b c p l s y

theorem cell_eq (F : RawFee) (q K j b c p l : ℕ)
    (hj : j ≤ K) (hc : c ≤ j+b) (hl : l ≤ q-K-b-p) (hq : K+b+p ≤ q) :
    cellRat F q K j b c p l / 2048^p =
      (cellNat F q K j b c p l : ℚ) / 2^(cellShift q (K-j) p) := by
  simp only [cellRat,cellNat,Nat.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc,mul_div_assoc,
    normalized _ _ q K j b c p l s y hj hc (Nat.lt_succ_iff.mp (mem_range.mp hs)) hl hq,
    ← mul_div_assoc,← Nat.cast_mul]

def raw (q : ℕ) (d : Fin 4) (m v : Mask) (K j b p : ℕ) : RawFee :=
  if 5 ≤ K ∨ 6 ≤ j+b then
    if v = ∅ then fun s y =>
      (feeUnitNum q (fun reg => foldedXMax q K reg.high) s p y,42*q)
    else fun s y =>
      (feeNum q (fun reg => foldedXMax q K reg.high)
        (fun reg => foldedZMax q reg.high s) s p y,84*q+11*s)
  else fun s y =>
    (feeNum q (fun reg => foldedXClass q d K m reg.high)
      (fun reg => foldedZClass q (lateClass v (limitOf q (j+b))) v reg.high s) s p y,
      84*q+11*s)

theorem masks (q : ℕ) (d : Fin 4) (m : Mask) (K j b c p l : ℕ) (D : Mask → ℚ) :
    pairRearP roundedPrices q d m K j b c p l D =
      ∑ v, D v * cellRat (raw q d m v K j b p) q K j b c p l := by
  unfold pairRearP
  by_cases h : 5 ≤ K ∨ 6 ≤ j+b
  · rw [if_pos h,← Finset.add_sum_erase _ _ (mem_univ (∅ : Mask)),Finset.sum_mul]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
    · rw [raw,if_pos h,if_pos rfl]
      <;> rfl
    · intro v hv
      rw [raw,if_pos h,if_neg (mem_erase.mp hv).1]
      <;> rfl
  · rw [if_neg h,splitRear_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [raw,if_neg h]
    <;> rfl

theorem rear_eq (q : ℕ) (d : Fin 4) (m : Mask) (K j b c p l : ℕ) (D : Mask → ℚ)
    (hj : j ≤ K) (hc : c ≤ j+b) (hl : l ≤ q-K-b-p) (hq : K+b+p ≤ q) :
    pairRearP roundedPrices q d m K j b c p l D / 2048^p =
      ∑ v, D v * ((cellNat (raw q d m v K j b p) q K j b c p l : ℚ) /
        2^(cellShift q (K-j) p)) := by
  rw [masks,Finset.sum_div]
  exact Finset.sum_congr rfl fun v _ => by rw [mul_div_assoc,cell_eq _ _ _ _ _ _ _ _ hj hc hl hq]

#print axioms cell_eq
#print axioms masks
#print axioms rear_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
