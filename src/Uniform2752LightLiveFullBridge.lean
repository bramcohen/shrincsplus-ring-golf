import Uniform2754LightLiveFull
import Uniform2752LightLiveLastBridge

/-! UNTESTED. Bridge from `LightPriceDigits.liveFull` to `FittedLoad.liveFullTile`: `den` and `radix` are
`denFixed` and `radixFixed` by definition, so `liveFullTile_eq_live` states `liveFullTile` as `liveFull` of the
width, with the stage data read from the load and the arrivals. No `sorry`. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000

namespace FittedLoad
open Contacts Cover Batch
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open _root_.Uniform2754.LightRecordCeiling
open _root_.Uniform2754.LightPriceDigits (liveFull denFixed radixFixed)

theorem den_fixed (u b : ℕ) : denFixed u b = den u b := rfl

theorem radix_fixed (b : ℕ) : radixFixed b = radix b := rfl

theorem liveFullTile_eq_live (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply)
    (k x : ℕ) :
    F.liveFullTile t tags slots extra hits T i S k x =
      liveFull (Event.width i) (t.val+1) k x (fun b => advanceUnit (Event.width i) b (t.val+1) 1)
        (F.base i 0) (fun h k x y z a c d => F.last h ⟨k, x, y, z, a, c, d⟩ * H (t.val+1)) (tags i 0)
        (fun m => F.base i m) (fun b => F.stockMenu tags slots i b)
        (fun b => FitMenu.countView (T i b) k x) (fun b h => (S b).lanes h k) (fun m => tags i m)
        (slots i) (extra i) (hits i) := by
  simp only [liveFullTile, liveFull, den_fixed, radix_fixed]

#print axioms liveFullTile_eq_live
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
