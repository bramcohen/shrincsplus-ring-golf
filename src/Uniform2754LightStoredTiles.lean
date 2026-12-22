import Uniform2754LightThreeStored
import Uniform2754LightWindowTile

/-! UNTESTED. Independent `windowTile` checks for the two families of `threeStoredData`: `firstTile` for the
stage-six rows of each width, `middleTile` for each interior stage. `first_of_tiles` and `middle_of_tiles`
recover exactly the `first` and `middle` premises. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def firstTile (base : Fin 3 → ℕ → Menu) (tags : Fin 3 → ℕ → Menu) (i : Fin 3) (k x : ℕ) : Bool :=
  windowTile 3 k x (threeStageCheck (Event.width i) (threeStored base tags i 1))

def middleTile (base : Fin 3 → ℕ → Menu) (tags : Fin 3 → ℕ → Menu) (i : Fin 3) (m k x : ℕ) : Bool :=
  windowTile 3 k x (threeInnerRow (Event.width i) (7-(m+1))
    (threeStored base tags i (m+1)) (threeStored base tags i m))

theorem first_of_tiles (base : Fin 3 → ℕ → Menu) (tags : Fin 3 → ℕ → Menu)
    (tiles : ∀ i, ∀ k ≤ 3, ∀ x, x ≤ 3-k → firstTile base tags i k x = true) :
    ∀ i, ∀ k ≤ 3,
      windowSlice 3 k (threeStageCheck (Event.width i) (threeStored base tags i 1)) = true :=
  fun i k hk => windowSlice_of_tiles 3 k _ (tiles i k hk)

theorem middle_of_tiles (base : Fin 3 → ℕ → Menu) (tags : Fin 3 → ℕ → Menu)
    (tiles : ∀ i, ∀ m, 1 ≤ m → m < 5 → ∀ k ≤ 3, ∀ x, x ≤ 3-k → middleTile base tags i m k x = true) :
    ∀ i, ∀ m, 1 ≤ m → m < 5 → ∀ k ≤ 3,
      windowSlice 3 k (threeInnerRow (Event.width i) (7-(m+1))
        (threeStored base tags i (m+1)) (threeStored base tags i m)) = true :=
  fun i m h1 h5 k hk => windowSlice_of_tiles 3 k _ (tiles i m h1 h5 k hk)

#print axioms first_of_tiles
#print axioms middle_of_tiles
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
