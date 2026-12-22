import Uniform2754LightCompactChecks
import Uniform2754LightThirdAll21

/-! UNTESTED. The load 21 width 16 stage three case removed from `CompactDots`, supplied by the combined proof `thirdDotCube21`, the original exception kept. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (JointStrip TraceRows Strips)

open _root_.Uniform2754.LightNumericBill (receiptCheck dotCube lateOccupancy lateDot_test lateOccupancy_eq)

open _root_.Uniform2754.LightNumericBill (dotCube lateOccupancy)

/-- UNTESTED. The compact width 16 setup at load 21 is the concrete `smallSetup21`; the load 21 cube is then `thirdDotCube21`. -/
theorem compactLate_zero_21 : compactLate 0 21 = WarmCore.Intake.Light.smallSetup21 := rfl

/-- UNTESTED. The stage three dot cube on the selected occupancy at load 21, width 16, from `thirdDotCube21`. -/
theorem dotCube3_compact21 : dotCube (compactLate 0 21) 3 (lateOccupancy (compactLate 0 21) 3) = true := by
  rw [compactLate_zero_21]
  exact WarmCore.Intake.Light.Stream.thirdDotCube21

/-- UNTESTED. `CompactDots` without the second solved case: the original exception `t = 19`, width 16, stage three stays excluded and `t = 20`, width 16,
stage three is removed as well. -/
def CompactDotsRest : Prop :=
  ∀ (t : Fin 28) (i : Fin 3) (j : ℕ), 19 ≤ t.val → 3 ≤ j → j < 6 → ¬ (t = 19 ∧ i = 0 ∧ j = 3) →
    ¬ (t = 20 ∧ i = 0 ∧ j = 3) →
    dotCube (compactLate i (t.val + 1)) j (lateOccupancy (compactLate i (t.val + 1)) j) = true

/-- UNTESTED. The old obligation `CompactDots` from the reduced one, supplying the load 21 case through the combined proof. -/
theorem compactDots_of_rest (h : CompactDotsRest) : CompactDots := by
  intro t i j ht h3 h6 hx
  by_cases hc : t = 20 ∧ i = 0 ∧ j = 3
  · obtain ⟨rfl, rfl, rfl⟩ := hc
    exact dotCube3_compact21
  · exact h t i j ht h3 h6 hx hc

#print axioms dotCube3_compact21
#print axioms compactDots_of_rest
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
