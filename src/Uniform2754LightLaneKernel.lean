import Uniform2754LightWeightKey
import Uniform2754LightRecordPrice

/-! UNTESTED. Reuse the same six by four kernel at every window with the same first count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

abbrev LaneTable := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def laneKernel (u b : ℕ) (p : Menu) (i j : Bool) : LaneTable :=
  fun k n e g d => slotPart (k+n) (fun s h t =>
    slicedWord 5 u b k e (n-e) s i j h t *
      (p g 0 ^ s * p g 1 ^ (k+n-s))) g d

def kernelWeight (q : ℕ) (p : Menu) (K : LaneTable) (w : Window) (n e : ℕ) :=
  ∑ g ∈ range 6, ∑ d ∈ range 4, recordFactor p q w n g d * K w.k n e g d

theorem kernelWeight_eq (u b q : ℕ) (p : Menu) (i j : Bool) (w : Window) (n e : ℕ) :
    kernelWeight q p (laneKernel u b p i j) w n e = laneWeight u b q p i j w n e := by
  have expand : laneWeight u b q p i j w n e =
      ∑ s ∈ range (w.k+n+1), ∑ h : Bool, ∑ t : Fin 4,
        slicedWord 5 u b w.k e (n-e) s i j h t *
          P q p h true (Paired.Duty.fullStep w q (w.k+n) s (slotHitIndex (w.k+n) s t)) := by
    unfold laneWeight eWeight
    rw [lightSumTo_eq]
    refine sum_congr rfl fun s _ => ?_
    simp only [lightSumTo_eq, lightRangeTwo, lightRangeFour, lightBoolSum, lightFinFour]
    rfl
  rw [expand]
  refine (slot_group_dependent (w.k+n)
    (fun g s h t => slicedWord 5 u b w.k e (n-e) s i j h t *
      (p g 0 ^ s * p g 1 ^ (w.k+n-s))) (recordFactor p q w n)).trans ?_
  refine sum_congr rfl fun s hs => sum_congr rfl fun h _ => sum_congr rfl fun t _ => ?_
  rw [← recordFactor_eq p q w n s h _ (Nat.le_of_lt_succ (mem_range.mp hs))]
  ac_rfl

#print axioms kernelWeight_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
