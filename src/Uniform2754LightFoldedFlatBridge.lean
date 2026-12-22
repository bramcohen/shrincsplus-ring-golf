import Uniform2754LightFoldedFlat
import Uniform2754LightSparseFold

/-! UNTESTED. `foldedSparse_flat`: `foldedSparse u b q p i j w` is `foldedFlat` with `D = den u b`, `R = 16*radix b`,
the incoming word, the sliced word and the menu price read off the window; it holds by definition. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem foldedSparse_flat (u b q : ℕ) (p : Menu) (i j : Bool) (w : Window) :
    foldedSparse u b q p i j w =
      foldedFlat (den u b) (16*radix b) q w.k w.x (incomingWord u b q w)
        (fun e l s hb t => slicedWord 5 u b w.k e l s i j (decide (hb = 1))
          ⟨t % 4, Nat.mod_lt _ (by decide)⟩)
        (fun n hb s hit => P q p (decide (hb = 1)) true (Paired.Duty.fullStep w q (w.k+n) s hit)) := rfl

#print axioms foldedSparse_flat
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
