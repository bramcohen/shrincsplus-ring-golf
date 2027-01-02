import SourceThermalSeries2752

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

def backwards (c D : ℕ) := seriesTo D (fun i => priceTick c (D-i))

theorem thermalIndex (c D y A B T : ℕ) (h : y+A+B+T ≤ D) :
    (thermalSeries A B T (backwards c D)).coeff (D-y) = contracted c y A B T := by
  rw [thermalSeries,peel _ _ _ _ (by omega),contracted]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  rw [peel _ _ _ _ (by omega),Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [mem_range] at hv
  rw [peel _ _ _ _ (by omega),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [mem_range] at hw
  rw [backwards,seriesToCoeff _ _ _ (by omega)]
  simp only [thermalLine,coefficient,one_pow,
    show D-(D-y-u-v-w) = y+u+v+w by omega,
    show A+B+T-(u+v+w) = A-u+(B-v)+(T-w) by omega,
    pow_add]
  ring

def panelPoly (q c A B T : ℕ) (U : ℕ → ℕ) :=
  seriesTo q U * thermalSeries A B T (backwards c (q+A+B+T))

theorem panelIndex (q c A B T : ℕ) (U : ℕ → ℕ) :
    (panelPoly q c A B T U).coeff (q+A+B+T) =
      ∑ y ∈ range (q+1), U y * contracted c y A B T := by
  rw [panelPoly,peel _ _ _ _ (by omega)]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [mem_range] at hy
  rw [thermalIndex _ _ _ _ _ _ (by omega)]

#print axioms thermalIndex
#print axioms panelIndex
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
