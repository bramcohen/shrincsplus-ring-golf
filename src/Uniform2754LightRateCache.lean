import Uniform2754LightPositiveSound
import Uniform2754LightPositiveCompute

/-! UNTESTED. Choose the cached rate batches independently at each remaining count. Missing batches are computed from the packed mass and require no witnesses. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


open _root_.Uniform2754.LightPositiveBatch (batch computedTables batch_computed)

abbrev KeepRate := ℕ → Fin 3 → ℕ → Bool

def rateData (keepRate : KeepRate) (X : PositiveData) : PositiveData :=
  fun r i b => if keepRate r i b then X r i b
    else computedTables (den (Event.width i) b) (num (Event.width i) b) r

def rateTest (keepRate : KeepRate) (X : PositiveData) (i : Fin 3) (b r : ℕ) :=
  if keepRate r i b then
    batch (den (Event.width i) b) (num (Event.width i) b) r (positiveLimit b) (X r i b)
  else true

theorem compactStripe_rate (keepRate : KeepRate) (X : PositiveData) (i : Fin 3) (b r : ℕ) :
    compactStripe (positiveData (rateData keepRate X)) i b r = rateTest keepRate X i b r := by
  rw [compactStripe_positive]
  by_cases keep : keepRate r i b = true
  · simp only [rateData, rateTest, if_pos keep]
  · simp only [rateData, rateTest, if_neg keep, batch_computed]

theorem TenStripes.of_rates {top : Fin 28} {keepRate : KeepRate} {X : PositiveData}
    (early : ∀ i b, 2 ≤ b → b ≤ 4 → ∀ r ≤ top.val+1, rateTest keepRate X i b r = true)
    (late : ∀ r ≤ top.val+1, rateTest keepRate X 0 5 r = true) :
    TenStripes top (compactArrivals (top.val+1) (positiveData (rateData keepRate X))) := by
  apply TenStripes.of_compact
  intro r hr
  have row (i : Fin 3) : compactTriple (positiveData (rateData keepRate X)) r i = true := by
    simp only [compactTriple, compactStripe_rate, early i 2 (by decide) (by decide) r hr,
      early i 3 (by decide) (by decide) r hr, early i 4 (by decide) (by decide) r hr,
      Bool.and_true]
  simp only [compactTen, row, compactStripe_rate, late r hr, Bool.and_true]

#print axioms TenStripes.of_rates
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
