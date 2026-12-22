import Uniform2754LightCompactChecks
import Uniform2754LightClippedRows
import Uniform2754LightThirdRow21
import Uniform2754LightThirdRow32
import Uniform2754LightThirdRow64

/-! UNTESTED. The three row pilots in the compact late stage three obligations. -/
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

open _root_.Uniform2754.LightNumericBill (dotCube lateOccupancy ClippedRow clippedRow_of_full dotCube_of_rows_split)

/-- UNTESTED. The dot cube of the compact width sixteen setup at load twenty-one, stage three, from positive layers: layer zero is the row
pilot `thirdRow21`, since `compactLate 0 21` is `smallSetup21` and `lateOccupancy` at stage three is `thirdZero`. -/
theorem compactDot21_of_positive
    (rest : ∀ l, 1 ≤ l → l < 10 → ClippedRow (compactLate 0 21) 3 (lateOccupancy (compactLate 0 21) 3) l) :
    dotCube (compactLate 0 21) 3 (lateOccupancy (compactLate 0 21) 3) = true := by
  apply dotCube_of_rows_split _ _ _ 1 _ rest
  intro l hl
  obtain rfl : l = 0 := by omega
  exact clippedRow_of_full _ _ _ _ (fun i g hi hg => WarmCore.Intake.Light.Stream.thirdRow21 i hi g hg)

/-- UNTESTED. As `compactDot21_of_positive` for width thirty-two at load twenty, from `thirdRow32`. -/
theorem compactDot32_of_positive
    (rest : ∀ l, 1 ≤ l → l < 10 → ClippedRow (compactLate 1 20) 3 (lateOccupancy (compactLate 1 20) 3) l) :
    dotCube (compactLate 1 20) 3 (lateOccupancy (compactLate 1 20) 3) = true := by
  apply dotCube_of_rows_split _ _ _ 1 _ rest
  intro l hl
  obtain rfl : l = 0 := by omega
  exact clippedRow_of_full _ _ _ _ (fun i g hi hg => WarmCore.Intake.Light.Stream.thirdRow32 i hi g hg)

/-- UNTESTED. As `compactDot21_of_positive` for width sixty-four at load twenty, from `thirdRow64`. -/
theorem compactDot64_of_positive
    (rest : ∀ l, 1 ≤ l → l < 10 → ClippedRow (compactLate 2 20) 3 (lateOccupancy (compactLate 2 20) 3) l) :
    dotCube (compactLate 2 20) 3 (lateOccupancy (compactLate 2 20) 3) = true := by
  apply dotCube_of_rows_split _ _ _ 1 _ rest
  intro l hl
  obtain rfl : l = 0 := by omega
  exact clippedRow_of_full _ _ _ _ (fun i g hi hg => WarmCore.Intake.Light.Stream.thirdRow64 i hi g hg)

#print axioms compactDot21_of_positive
#print axioms compactDot32_of_positive
#print axioms compactDot64_of_positive
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
