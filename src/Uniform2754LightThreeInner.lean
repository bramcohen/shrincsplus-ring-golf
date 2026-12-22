import Uniform2754LightThreeChainData
import Uniform2754LightSparsePass

/-! UNTESTED. Only indices one through five need storage. Index six is used by the stage proof alone. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def threeExtend (base : Fin 3 → ℕ → Menu) (r : Fin 3 → ℕ → Menu) (i : Fin 3) (m : ℕ) :=
  if m = 6 then FitMenu.advanceMenu (Event.width i) 1 3 ((three base).base i 6) (r i 5)
  else r i m

def threeInnerRow (u b : ℕ) (p next : Menu) (w : Window) :=
  decide (∀ h : Bool, 999 * FitMenu.sparsePass u b 3 next h true w ≤
    1000 * budget u b 3 p h w)

theorem threeExtend_inner (base : Fin 3 → ℕ → Menu) (r : Fin 3 → ℕ → Menu) (i : Fin 3)
    (rows : ∀ m, 1 ≤ m → m < 5 → ∀ k ≤ 3,
      windowSlice 3 k (threeInnerRow (Event.width i) (7-(m+1)) (r i (m+1)) (r i m)) = true)
    (m : ℕ) (hm : 1 ≤ m) (lt : m < 6) :
    Stage (Event.width i) (7-(m+1)) 3 (threeExtend base r i (m+1)) (threeExtend base r i m) := by
  by_cases last : m = 5
  · subst m
    have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
    have hd := (Paired.validUnit hu (show 1 < 11 by decide)).1
    have hr : 0 < radix 1 := by unfold radix; split_ifs <;> decide
    have pos : 0 < 1000 * advanceUnit (Event.width i) 1 3 1 := by
      unfold advanceUnit Paired.Duty.Numeric.scale
      positivity
    intro h w hw
    change 999 * _ ≤ 1000 * (advanceUnit (Event.width i) 1 3 1 *
      P 3 (FitMenu.advanceMenu (Event.width i) 1 3 ((three base).base i 6) (r i 5)) h true w)
    rw [← mul_assoc]
    have paid := FitMenu.fit_covers
      (fun j v => 999 * FitMenu.stageCost (Event.width i) 1 3 (r i 5) j v)
      ((three_valid base).bases i 6 (by decide)) pos h w hw
    rw [FitMenu.stageCost_eq] at paid
    exact paid
  · simp only [threeExtend, if_neg (show m+1 ≠ 6 by omega), if_neg (show m ≠ 6 by omega)]
    intro h w hw
    have check := windowSlice_sound (rows m hm (by omega)) w hw
    unfold threeInnerRow at check
    have bound := of_decide_eq_true check h
    rw [FitMenu.sparsePass_stage, FitMenu.stageCost_eq] at bound
    exact bound

#print axioms threeExtend_inner
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
