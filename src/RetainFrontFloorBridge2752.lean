import RetainFrontBridge2752
import RetainFrontFloor2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.WideFinal
noncomputable section
set_option autoImplicit false
open RetainFrontFloor2752

theorem front_cap {q : ℕ} (lo : 6 ≤ q) (hi : q ≤ 19) :
    Ordinary2754.cap q = word q := by
  interval_cases q <;> rfl

theorem earlyBlock_floor {q r b n : ℕ} (lo : 6 ≤ q) (hi : q ≤ 19)
    (hr : r ≤ min 4 (q-b)) (hn : n ≤ budget q) (d : Fin 4) (v : ℕ) (big : Bool) (i : ℕ) :
    earlyBlock r q d b (LightMaskList.maskOf v) big n i = 0 := by
  rw [earlyBlock_eq, front_cap lo hi]
  exact block_zero lo hi hr hn d v big i

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.WideFinal
