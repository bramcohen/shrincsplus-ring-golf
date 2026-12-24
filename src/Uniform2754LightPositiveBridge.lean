import Uniform2754LightPositiveBatch
import Uniform2754LightArrivalPositive
import Uniform2754LightCompactTen

/-! UNTESTED. The raw table has no k, x or first tag index and never reads the constant coefficient. Only the two last stages restrict the pair of colored labels. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


open _root_.Uniform2754.LightPositiveBatch (Data)

abbrev PositiveData := ℕ → Fin 3 → ℕ → Data

def positiveData (X : PositiveData) (r : ℕ) : Arrivals := fun i b w =>
  FitMenu.zeroOne (X r i b w.y w.z w.ty w.tz)

def positiveLimit (b a z : ℕ) :=
  if b ≤ 2 then min (tagRangeSize z) (FitMenu.tailLimit b a) else tagRangeSize z

theorem compactStripe_positive (X : PositiveData) (i : Fin 3) (b r : ℕ) :
    compactStripe (positiveData X) i b r =
      _root_.Uniform2754.LightPositiveBatch.batch (den (Event.width i) b) (num (Event.width i) b) r (positiveLimit b) (X r i b) := by
  by_cases small : b ≤ 2
  · simp only [compactStripe, if_pos small, FitMenu.limitedArrivalTile, positiveData,
      FitMenu.checkArrivalPositive_eq, _root_.Uniform2754.LightPositiveBatch.batch, positiveLimit] <;> rfl
  · simp only [compactStripe, if_neg small, FitMenu.arrivalTile, positiveData,
      FitMenu.checkArrivalPositive_eq, _root_.Uniform2754.LightPositiveBatch.batch, positiveLimit] <;> rfl

#print axioms compactStripe_positive
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
