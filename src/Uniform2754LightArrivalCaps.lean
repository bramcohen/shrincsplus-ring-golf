import Uniform2754LightWindowComplete
import Uniform2754LightArrivalSlices
import Uniform2754LightCapSlices

/-! UNTESTED. The cap scan reads prechecked arrival lanes for both flags. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def tableCapSlice (u b q : ℕ) (base prev : Menu)
    (T : Window → ℕ → ℕ → ℕ) (row : ℕ → ℕ) (k : ℕ) :=
  capSlice q (1000 * advanceUnit u b q 1) base
    (fun h w => 999 * tablePass u b q prev h true w (T (firstZero w))) row k

theorem capSlices_of_table {u b q : ℕ} {base prev : Menu}
    {T : Window → ℕ → ℕ → ℕ} {row : ℕ → ℕ}
    (arr : ∀ k ≤ q, arrivalSlice u b q T k = true)
    (ok : ∀ k ≤ q, tableCapSlice u b q base prev T row k = true) :
    ∀ k ≤ q, capSlice q (1000 * advanceUnit u b q 1) base
      (fun h w => 999 * sparsePass u b q prev h true w) row k = true := by
  unfold tableCapSlice at ok
  unfold capSlice
  apply windowSlice_iff.mpr
  intro w hw
  have both := fun h => capSlice_sound ok h w hw
  simp only [Bool.and_eq_true, withinCap]
  constructor
  · simpa only [withinCap, tablePass_of_slices u b q T arr prev false true w hw] using both false
  · simpa only [withinCap, tablePass_of_slices u b q T arr prev true true w hw] using both true

#print axioms capSlices_of_table
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
