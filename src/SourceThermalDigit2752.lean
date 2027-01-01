import SourceThermalIndex2752
import Uniform2754RimArithmeticDefPack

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

def panelRead (q c A B T : ℕ) (U : ℕ → ℕ) (r : ℕ) :=
  let D := q+A+B+T
  seriesRead q U r * ((8*r+8)^A * ((4*r+8)^B *
    ((r+8)^T * seriesRead D (fun i => priceTick c (D-i)) r)))

theorem panelRead_eq (q c A B T : ℕ) (U : ℕ → ℕ) (r : ℕ) :
    (panelPoly q c A B T U).eval r = panelRead q c A B T U r := by
  simp only [panelPoly,eval_mul,series_eval,backwards,seriesRead_eq,panelRead]

def panelDigit (q c A B T : ℕ) (U : ℕ → ℕ) :=
  let R := panelRead q c A B T U 1 + 1
  panelRead q c A B T U R / R^(q+A+B+T) % R

theorem panelDigit_eq (q c A B T : ℕ) (U : ℕ → ℕ) :
    panelDigit q c A B T U = ∑ y ∈ range (q+1), U y * contracted c y A B T := by
  rw [← panelIndex]
  have h := packed_digit (q+A+B+T) _ (panelPoly q c A B T U)
    (Nat.lt_succ_self _)
  simp only [panelRead_eq] at h
  exact h

def digitCell (F : RawFee) (q K j b c p l : ℕ) :=
  ∑ s ∈ range (K-j+1), (K-j).descFactorial s *
    (panelDigit q c (j+b-c) (K-j-s+l) (q-K-b-p-l)
      (fun y => feeGrid (F s y).1 ((F s y).2+11*p) (bits s p y)) *
      8^c * 4^(K-j-s))

theorem digitCell_eq (F : RawFee) (q K j b c p l : ℕ) :
    digitCell F q K j b c p l = cellNat F q K j b c p l := by
  simp only [digitCell,panelDigit_eq,Finset.sum_mul,Finset.mul_sum,cellNat]

#print axioms panelRead_eq
#print axioms panelDigit_eq
#print axioms digitCell_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
