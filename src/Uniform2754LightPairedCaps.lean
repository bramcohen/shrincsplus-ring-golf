import Uniform2754LightWeightPass
import Uniform2754LightArrivalCaps

/-! UNTESTED. The cap scan only reads the projected tables. The proof transfers
its result to the existing full and shared invoice certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def pairedCapSlice (u b q : ℕ) (base : Menu) (T : WeightTable) (W : Bool → WeightTable)
    (row : ℕ → ℕ) (k : ℕ) :=
  capSlice q (1000 * advanceUnit u b q 1) base
    (fun h w => 999 * pairedPass u b q T (W h) w) row k

theorem tableCaps_of_paired {u b q : ℕ} {base prev : Menu} {T : WeightTable}
    {W : Bool → WeightTable} {row : ℕ → ℕ}
    (arr : ∀ k ≤ q, arrivalSlice u b q T k = true)
    (weights : ∀ h, WeightValid u b q prev h true (W h))
    (ok : ∀ k ≤ q, pairedCapSlice u b q base T W row k = true) :
    ∀ k ≤ q, tableCapSlice u b q base prev T row k = true := by
  unfold pairedCapSlice at ok
  unfold tableCapSlice capSlice
  apply windowSlice_iff.mpr
  intro w hw
  have valid (h : Bool) : withinCap q (1000 * advanceUnit u b q 1) base
      (fun a v => 999 * tablePass u b q prev a true v (T (firstZero v))) row h w = true := by
    have checked := capSlice_sound ok h w hw
    simp only [withinCap, pairedPass_eq arr (weights h) w hw,
      tablePass_of_slices u b q T arr prev h true w hw] at checked ⊢
    exact checked
  rw [Bool.and_eq_true]
  exact ⟨valid false, valid true⟩

#print axioms tableCaps_of_paired
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
