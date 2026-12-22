import Uniform2754LightReduce21
import Uniform2754LightThirdAll32
import Uniform2754LightThirdAll64

/-! UNTESTED. The load 20 width 32 and width 64 stage three cases removed from `CompactDotsRest`, supplied by the combined proofs `thirdDotCube32` and `thirdDotCube64`. The compact setups at load 20 are the concrete `smallSetup32` and `smallSetup64` (`pair32l 20` and `pair64l 20` fall through to `firstPair32` and `firstPair64`); the identification is by unification, as the combined proofs are about those concrete setups. The two original exceptions (load 20 and load 21, width 16, stage three) are not reintroduced: the load 21 one is supplied by `dotCube3_compact21` of `Reduce21`, the load 20 width 16 one stays excluded as before. -/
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

/-- UNTESTED. The stage three dot cube on the selected occupancy at load 20, width 32. -/
theorem dotCube3_compact32 : dotCube (compactLate 1 20) 3 (lateOccupancy (compactLate 1 20) 3) = true := by
  exact WarmCore.Intake.Light.Stream.thirdDotCube32

/-- UNTESTED. The stage three dot cube on the selected occupancy at load 20, width 64. -/
theorem dotCube3_compact64 : dotCube (compactLate 2 20) 3 (lateOccupancy (compactLate 2 20) 3) = true := by
  exact WarmCore.Intake.Light.Stream.thirdDotCube64

/-- UNTESTED. `CompactDotsRest` without the load 20 width 32 and width 64 stage three cases. -/
def CompactDotsRest20 : Prop :=
  ∀ (t : Fin 28) (i : Fin 3) (j : ℕ), 19 ≤ t.val → 3 ≤ j → j < 6 → ¬ (t = 19 ∧ i = 0 ∧ j = 3) →
    ¬ (t = 20 ∧ i = 0 ∧ j = 3) → ¬ (t = 19 ∧ i = 1 ∧ j = 3) → ¬ (t = 19 ∧ i = 2 ∧ j = 3) →
    dotCube (compactLate i (t.val + 1)) j (lateOccupancy (compactLate i (t.val + 1)) j) = true

/-- UNTESTED. The previous reduced obligation from this one, supplying both load 20 cases. -/
theorem compactDotsRest_of_rest20 (h : CompactDotsRest20) : CompactDotsRest := by
  intro t i j ht h3 h6 hx hy
  by_cases h1 : t = 19 ∧ i = 1 ∧ j = 3
  · obtain ⟨rfl, rfl, rfl⟩ := h1
    exact dotCube3_compact32
  · by_cases h2 : t = 19 ∧ i = 2 ∧ j = 3
    · obtain ⟨rfl, rfl, rfl⟩ := h2
      exact dotCube3_compact64
    · exact h t i j ht h3 h6 hx hy h1 h2

/-- UNTESTED. The original obligation `CompactDots` from the doubly reduced one. -/
theorem compactDots_of_rest20 (h : CompactDotsRest20) : CompactDots :=
  compactDots_of_rest (compactDotsRest_of_rest20 h)

#print axioms dotCube3_compact32
#print axioms dotCube3_compact64
#print axioms compactDots_of_rest20
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
