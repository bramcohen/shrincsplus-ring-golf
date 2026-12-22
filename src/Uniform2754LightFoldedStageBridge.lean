import Uniform2754LightFoldedStage
import Uniform2754LightFoldedFlatBridge
import Uniform2754LightIncomingGenBridge
import Uniform2754LightSlicedGenBridge
import Uniform2754LightLiveFullBridge

/-! UNTESTED. `foldedSparse_stage`: at load three, `foldedSparse u b 3 p i j w` is `foldedStage` with the window fields and
the menu price `P 3 p` of the full step, for every stage `b`, through `foldedSparse_flat`, `incoming_gen`,
`slicedWord_stage`, `den_fixed` and `radix_fixed`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu
open _root_.Uniform2754.LightCost (foldedStage)
open _root_.Uniform2754.LightIncomingFixed (incomingGen)
open _root_.Uniform2754.LightSlicedFixed (slicedStage)

theorem foldedSparse_stage (u b : ℕ) (p : Menu) (i j : Bool) (w : Window) :
    foldedSparse u b 3 p i j w =
      foldedStage u b i j w.k w.x w.y w.z w.ty w.tz
        (fun n hb s hit => P 3 p (decide (hb = 1)) true (Paired.Duty.fullStep w 3 (w.k+n) s hit)) := by
  rw [foldedSparse_flat]
  unfold foldedStage
  rw [FittedLoad.den_fixed, FittedLoad.radix_fixed]
  congr 1
  · funext r
    exact (incoming_gen u b w r).symm
  · funext e l s hb t
    exact slicedWord_stage u b w.k e l s i j (decide (hb = 1)) ⟨t % 4, Nat.mod_lt _ (by decide)⟩

#print axioms foldedSparse_stage
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
