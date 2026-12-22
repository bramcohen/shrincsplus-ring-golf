import Uniform2754LightThreeChainData
import Uniform2754LightThreeRestart
import Uniform2754LightWindowComplete
import Uniform2754LightExactHits

/-! UNTESTED. Reference certificate for widths with no supplied tag tables. Only the final numeric bill remains. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def threeComputed (base : Fin 3 → ℕ → Menu) (i : Fin 3) (m : ℕ) : Menu :=
  if m = 0 then groupMenu Lcap else FitMenu.threeMenus (Event.width i) ((three base).base i) m

def threeComputedData (base : Fin 3 → ℕ → Menu)
    (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S) : ThreeChainData base := by
  have low (i : Fin 3) (g j : ℕ) (hj : j < 4) : (three base).base i 0 g j = S := by
    change max 1 (base i 0 g j) = S
    rw [neutral i g j hj, max_eq_right (by decide : 1 ≤ S)]
  have live (i : Fin 3) (m : ℕ) (hm : 0 < m) :
      threeComputed base i m = FitMenu.chain (Event.width i) 3 ((three base).base i) Lthree m := by
    rw [threeComputed, if_neg (by omega), FitMenu.threeMenus_eq _ _ (low i)]
  refine {
    r := threeComputed base
    hits := fun i => FitMenu.exactHits (Event.width i) 3 ((three base).base i 6) (threeComputed base i 5)
    zero := fun _ => rfl
    same := ?_
    rowsSix := ?_
    inner := ?_
    checked := fun i => FitMenu.exactHits_checked _ _ _ _ }
  · intro i m _ g j hj
    cases m with
    | zero =>
      rw [low i g j hj]
      exact (if_pos hj : groupMenu Lcap g j = S)
    | succ m =>
      rw [live i _ (by omega), FitMenu.chain, FitMenu.fit, if_pos hj]
  · intro i
    rw [live i 1 (by decide), FitMenu.threeStep_eq _ _ (low i)]
    apply windowSlice_iff.mpr
    intro w hw
    unfold threeStageCheck
    apply decide_eq_true
    intro h
    rw [budget, FitMenu.threeStep, FitMenu.liveFit_eq, ← mul_assoc]
    exact FitMenu.fit_covers
      (fun j v => 999 * _root_.Uniform2754.LightCost.sumTo (threeCost (Event.width i) 6 v j true) 4)
      ((three_valid base).bases i 1 (by decide)) (advance_pos i 6 3 (by decide)) h w hw
  · intro i m hm lt
    rw [live i (m+1) (by omega), live i m hm]
    exact FitMenu.step i 3 ((three base).base i) Lthree m lt ((three_valid base).bases i _ (by omega))

#print axioms threeComputedData
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
