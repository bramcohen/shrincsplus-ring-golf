import Uniform2754LightCompactChecks
import Uniform2754LightLateBandsAll

/-! UNTESTED. The compact dot cubes from the per-column bands. -/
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

open _root_.Uniform2754.LightNumericBill (dotCube lateOccupancy dotCube_of_bands)
open WarmCore.Intake.Light.Stream (ageDot)

/-- UNTESTED. The exact band obligations of the compact setups: for every late load, width and stage `j` in `3 .. 5` except `t = 19`, width
sixteen, stage three (solved by `warmFour20`), at every column `l, c < 10` with `l + c <= q` the lower band `range (min 5 m)` and the upper
band `range (m - 5)` shifted by five, where `m = min 10 (q+1-l-c)`, of `ageDot` on the selected occupancy. -/
def CompactBands : Prop :=
  ∀ (t : Fin 28) (i : Fin 3) (j : ℕ), 19 ≤ t.val → 3 ≤ j → j < 6 → ¬ (t = 19 ∧ i = 0 ∧ j = 3) →
    let s := compactLate i (t.val + 1)
    (∀ l c, l < 10 → c < 10 → l + c ≤ s.q →
      (List.range (min 5 (min 10 (s.q + 1 - l - c)))).all (ageDot s j (lateOccupancy s j) l c) = true) ∧
    (∀ l c, l < 10 → c < 10 → l + c ≤ s.q →
      (List.range (min 10 (s.q + 1 - l - c) - 5)).all (fun g => ageDot s j (lateOccupancy s j) l c (g + 5)) = true)

/-- UNTESTED. The band obligations give the compact dot cubes, through `dotCube_of_bands`. -/
theorem compactDots_of_bands (h : CompactBands) : CompactDots :=
  fun t i j ht h3 h6 hx => dotCube_of_bands _ j _ (h t i j ht h3 h6 hx).1 (h t i j ht h3 h6 hx).2

#print axioms compactDots_of_bands
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
