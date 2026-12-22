import Uniform2754LightStoredMenu
import Uniform2754LightMenuPriceBridge
import Uniform2754LightThreeStored

/-! UNTESTED. `threeStored_fixed`: `threeStored base tags i m` is `storedMenu` of the bases and tags of the width `i`, and
`foldedSparse_stored` states the load-three folded price at the stored menu with only the bases and tags as data. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
open _root_.Uniform2754.LightCost (foldedStage stepPrice)
open _root_.Uniform2754.LightInteriorFixed (storedMenu)

namespace FittedLoad

theorem threeStored_fixed (base tags : Fin 3 → ℕ → Menu) (i : Fin 3) (m : ℕ) :
    threeStored base tags i m = storedMenu (fun m => base i m) (fun m => tags i m) m := by
  unfold threeStored storedMenu
  funext g j
  by_cases h : m = 0
  · simp only [h, if_true]
    rfl
  · simp only [h, if_false]
    rfl

theorem foldedSparse_stored (base tags : Fin 3 → ℕ → Menu) (i : Fin 3) (m b : ℕ) (hi hj : Bool)
    (w : Window) :
    FitMenu.foldedSparse (Event.width i) b 3 (threeStored base tags i m) hi hj w =
      foldedStage (Event.width i) b hi hj w.k w.x w.y w.z w.ty w.tz
        (stepPrice 3 (storedMenu (fun m => base i m) (fun m => tags i m) m)
          w.k w.x w.y w.z w.tx w.ty w.tz) := by
  rw [threeStored_fixed]
  exact FitMenu.foldedSparse_menu (Event.width i) b _ hi hj w

#print axioms threeStored_fixed
#print axioms foldedSparse_stored
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
