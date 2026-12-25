import Uniform2754LightAdvanceFixed
import Uniform2752LightLiveFullBridge

/-! UNTESTED. `advanceFixed` is `advanceUnit` by definition (`scale b q = (16*radix b)^(q+1)`), so
`liveFullTile_eq_fixed` states `liveFullTile` as `liveFullFixed` with no advance argument. No `sorry`. -/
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
open _root_.Uniform2754.LightPriceDigits (liveFullFixed advanceFixed liveFull)

theorem advance_fixed (u b q R : ℕ) : advanceFixed u b q R = advanceUnit u b q R := rfl

theorem liveFullTile_eq_fixed (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply)
    (k x : ℕ) :
    F.liveFullTile t tags slots extra hits T i S k x =
      liveFullFixed (Event.width i) (t.val+1) k x
        (F.base i 0) (fun h k x y z a c d => F.last h ⟨k, x, y, z, a, c, d⟩ * H (t.val+1)) (tags i 0)
        (fun m => F.base i m) (fun b => F.stockMenu tags slots i b)
        (fun b => FitMenu.countView (T i b) k x) (fun b h => (S b).lanes h k) (fun m => tags i m)
        (slots i) (extra i) (hits i) := by
  rw [liveFullTile_eq_live]
  simp only [liveFullFixed, advance_fixed]

#print axioms liveFullTile_eq_fixed
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
