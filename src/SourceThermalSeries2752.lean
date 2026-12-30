import SourcePulse2752
import Uniform2754ChainRadiusProofJointLanePolynomial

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

theorem peel (n d : ℕ) (f : ℕ → ℕ) (P : ℕ[X]) (h : n ≤ d) :
    (seriesTo n f * P).coeff d = ∑ i ∈ range (n+1), f i * P.coeff (d-i) := by
  rw [seriesTo,Finset.sum_mul,finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show Polynomial.C (f i) * Polynomial.X^i * P =
    Polynomial.C (f i) * (P * Polynomial.X^i) by ring,
    coeff_C_mul,coeff_mul_X_pow',if_pos (by omega)]

def thermalLine (n w i : ℕ) := n.choose i * w^i * 8^(n-i)

def seriesRead (n : ℕ) (f : ℕ → ℕ) (r : ℕ) :=
  ∑ i ∈ range (n+1), f i * r^i

theorem seriesRead_eq (n : ℕ) (f : ℕ → ℕ) (r : ℕ) :
    (seriesTo n f).eval r = seriesRead n f r := by
  simp only [seriesTo,seriesRead,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

theorem line_read (n w r : ℕ) :
    (seriesTo n (thermalLine n w)).eval r = (w*r+8)^n := by
  rw [seriesRead_eq,seriesRead,add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [thermalLine,mul_pow,Nat.cast_id]
  ring

def thermalSeries (A B T : ℕ) (P : ℕ[X]) :=
  seriesTo A (thermalLine A 8) * (seriesTo B (thermalLine B 4) *
    (seriesTo T (thermalLine T 1) * P))

theorem series_eval (A B T r : ℕ) (P : ℕ[X]) :
    (thermalSeries A B T P).eval r =
      (8*r+8)^A * ((4*r+8)^B * ((r+8)^T * P.eval r)) := by
  simp only [thermalSeries,eval_mul,line_read,one_mul]

#print axioms peel
#print axioms seriesRead_eq
#print axioms line_read
#print axioms series_eval
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
