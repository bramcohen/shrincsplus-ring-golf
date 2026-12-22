import Uniform2754LightWindowTile
import Uniform2754LightWeightPass
import Uniform2754LightArrivalCaps

/-! UNTESTED. A count tile may be proved as soon as its continuation weights are
ready. The invoice checks the arrival digits separately. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def pairedCapTile (u b q : ℕ) (base : Menu) (T : WeightTable) (W : Bool → WeightTable)
    (row : ℕ → ℕ) (k x : ℕ) :=
  capTile q (1000 * advanceUnit u b q 1) base
    (fun h w => 999 * pairedPass u b q T (W h) w) row k x

theorem tableCaps_of_weightTiles {u b q : ℕ} {base prev : Menu} {T : WeightTable}
    {W : Bool → WeightTable} {row : ℕ → ℕ}
    (weights : ∀ h, WeightValid u b q prev h true (W h))
    (tiles : ∀ k ≤ q, ∀ x ≤ q-k, pairedCapTile u b q base T W row k x = true) :
    ∀ k ≤ q, tableCapSlice u b q base prev T row k = true := by
  unfold pairedCapTile at tiles
  unfold tableCapSlice capSlice
  apply windowSlice_iff.mpr
  intro w hw
  have valid (h : Bool) : withinCap q (1000 * advanceUnit u b q 1) base
      (fun a v => 999 * tablePass u b q prev a true v (T (firstZero v))) row h w = true := by
    have ready : ∀ k ≤ q, capSlice q (1000 * advanceUnit u b q 1) base
        (fun a v => 999 * pairedPass u b q T (W a) v) row k = true :=
      fun k hk => capSlice_of_tiles _ _ _ _ _ k (tiles k hk)
    have eq : pairedPass u b q T (W h) w = tablePass u b q prev h true w (T (firstZero w)) :=
      pairedPass_table w hw (fun n hn e he _ => (weights h).read w hw n e hn he)
    simpa only [withinCap, eq] using capSlice_sound ready h w hw
  rw [Bool.and_eq_true]
  exact ⟨valid false, valid true⟩

#print axioms tableCaps_of_weightTiles
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
