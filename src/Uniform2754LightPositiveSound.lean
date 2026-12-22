import Uniform2754LightPositiveBridge
import Uniform2754LightPositiveTen

/-! UNTESTED. A positive certificate for each remaining count covers all six stages at every smaller load. Count zero follows from the empty checker. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


open _root_.Uniform2754.LightPositiveBatch (ten ten_zero)

theorem compactTen_positive (X : PositiveData) (r : ℕ) :
    compactTen (positiveData X) r = ten X r := by
  simp only [compactTen, compactTriple, compactStripe_positive] <;> rfl

theorem TenStripes.of_positive {top : Fin 28} {X : PositiveData}
    (checked : ∀ r, 1 ≤ r → r ≤ top.val+1 → ten X r = true) :
    TenStripes top (compactArrivals (top.val+1) (positiveData X)) := by
  apply TenStripes.of_compact
  intro r hr
  rw [compactTen_positive]
  cases r with
  | zero => exact ten_zero X
  | succ r => exact checked (r+1) (by omega) hr

#print axioms TenStripes.of_positive
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
