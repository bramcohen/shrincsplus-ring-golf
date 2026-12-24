import Uniform2754LightMenuPrice
import Uniform2754LightFoldedStageBridge

/-! UNTESTED. `menuP_eq` and `stepPrice_eq` identify the Init-only prices with `P q p h true w` and the full-step price of
`foldedSparse`; `foldedSparse_menu` states `foldedSparse u b 3 p i j w` as `foldedStage` with `stepPrice`, so the
menu `p` is the only data left. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu
open _root_.Uniform2754.LightCost (foldedStage menuP stepPrice)

theorem menuP_eq (q : ℕ) (p : Menu) (h : Bool) (w : Window) :
    P q p h true w = menuP q p h w.k w.x w.y w.z w.tx w.ty w.tz := rfl

theorem stepPrice_eq (p : Menu) (w : Window) :
    stepPrice 3 p w.k w.x w.y w.z w.tx w.ty w.tz =
      fun n hb s hit => P 3 p (decide (hb = 1)) true (Paired.Duty.fullStep w 3 (w.k+n) s hit) := rfl

theorem foldedSparse_menu (u b : ℕ) (p : Menu) (i j : Bool) (w : Window) :
    foldedSparse u b 3 p i j w =
      foldedStage u b i j w.k w.x w.y w.z w.ty w.tz
        (stepPrice 3 p w.k w.x w.y w.z w.tx w.ty w.tz) := by
  rw [stepPrice_eq]
  exact foldedSparse_stage u b p i j w

#print axioms foldedSparse_menu
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
