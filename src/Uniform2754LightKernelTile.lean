import Uniform2754LightLaneKernel
import Uniform2754LightSlotSelect

/-! UNTESTED. The group determines the output flag. The hit selector handles the saturated row separately. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def oneSide (c : ℕ) (f : ℕ → Bool → Fin 4 → ℕ) (g d : ℕ) :=
  let h := decide (3 ≤ g)
  _root_.Uniform2754.LightCost.sumTo (fun s => selectHit c s g d h (f s h)) (c+1)

theorem oneSide_eq (c : ℕ) (f : ℕ → Bool → Fin 4 → ℕ) (g d : ℕ) :
    oneSide c f g d = slotPart c f g d := by
  rw [← selectedPart_eq]
  simp only [oneSide, selectedPart, lightSumTo_eq]
  refine sum_congr rfl fun s _ => ?_
  by_cases high : 3 ≤ g
  · have low : slotGroupIndex s false ≠ g := by simp [slotGroupIndex] <;> omega
    simp only [decide_eq_true high, selectHit, if_neg low, zero_add]
  · have upper : slotGroupIndex s true ≠ g := by simp [slotGroupIndex] <;> omega
    simp only [decide_eq_false high, selectHit, if_neg upper, add_zero]

def kernelTile (u b : ℕ) (p : Menu) (i j : Bool) (K : LaneTable) (k n e : ℕ) :=
  (List.range 6).all fun g => (List.range 4).all fun d =>
    K k n e g d == oneSide (k+n) (fun s h t =>
      slicedWord 5 u b k e (n-e) s i j h t *
        (p g 0 ^ s * p g 1 ^ (k+n-s))) g d

theorem kernelTile_iff (u b : ℕ) (p : Menu) (i j : Bool) (K : LaneTable) (k n e : ℕ) :
    kernelTile u b p i j K k n e = true ↔
      ∀ g < 6, ∀ d < 4, K k n e g d = laneKernel u b p i j k n e g d := by
  simp only [kernelTile, List.all_eq_true, List.mem_range, beq_iff_eq, oneSide_eq, laneKernel]

#print axioms kernelTile_iff
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
