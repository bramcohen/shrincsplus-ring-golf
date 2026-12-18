import Uniform2754ChainRadiusProofJointShiftLightPrune
import Uniform2754ChainRadiusProofJointShiftLightTrialTwo
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000




open PhysicalSum.ChainRim
namespace WideFinal


set_option maxHeartbeats 4500000




open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP


set_option maxHeartbeats 7500000
set_option maxRecDepth 44000


open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift



def cutLanes (n : ℕ) (d : Fin 4) (w : Window) (b L : ℕ) (F : OwnerFee) :=
  ∑ p ∈ range (min 26 (b-L)), ∑ t ∈ admissibleAges b w.x p,
    ∑ D ∈ Ico (L+1) (b-p+1), ∑ k ∈ range (D+1),
      coldRows n d w 0 0 (p-t) (D-k) *
        (hotRows n d w 0 0 t k * F p t false D k + quietRows n d w 0 0 t k * F p t true D k)

theorem cutLanesEq (n : ℕ) (d : Fin 4) (w : Window) (b L : ℕ) (F : OwnerFee)
    (free : ∀ p t a D k, D ≤ L → F p t a D k = 0) :
    splitLanes n d w 0 0 b w.x F = cutLanes n d w b L F := by
  unfold splitLanes cutLanes
  let X := fun p => ∑ t ∈ admissibleAges b w.x p,
    ∑ D ∈ range (b-p+1), ∑ k ∈ range (D+1),
      coldRows n d w 0 0 (p-t) (D-k) *
        (hotRows n d w 0 0 t k * F p t false D k + quietRows n d w 0 0 t k * F p t true D k)
  trans ∑ p ∈ range (min 26 (b-L)), X p
  · symm
    refine sum_subset (range_mono (by omega)) ?_
    intro p hp hn
    simp only [mem_range] at hp hn
    refine sum_eq_zero fun t _ => sum_eq_zero fun D hD => sum_eq_zero fun k _ => ?_
    have h := mem_range.mp hD
    simp only [free p t _ D k (by omega),mul_zero,add_zero]
  · refine sum_congr rfl fun p _ => sum_congr rfl fun t _ => ?_
    symm
    refine sum_subset (fun D h => mem_range.mpr (mem_Ico.mp h).2) ?_
    intro D hd hn
    simp only [mem_range,mem_Ico] at hd hn
    refine sum_eq_zero fun k _ => ?_
    simp only [free p t _ D k (by omega),mul_zero,add_zero]

theorem cutCache (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r L : ℕ)
    (ok : emptyFront r n d (n-w.k) m L) :
    cached R n d w s m r = cutLanes n d w (n-w.k) L (chosenFees R n d m r (n-w.k) s w.x) :=
  cutLanesEq _ _ _ _ _ _ (fun p t a D k => noFee ok R s w.x p t a D k)

theorem cutThree (R : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask)
    (h : d∈m) (small : w.k≤1) :
    cached R 3 d w s m 0 = cutLanes 3 d w (3-w.k) 1 (chosenFees R 3 d m 0 (3-w.k) s w.x) := by
  apply cutCache
  have z := trialNoDue d m h ⟨3-w.k-2,by omega⟩
  dsimp at z
  rwa [show 3-w.k-2+2=3-w.k by omega] at z
#print axioms cutThree
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
