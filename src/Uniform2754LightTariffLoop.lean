import Uniform2754LightTariffMasks
import Uniform2754LightMaskList
/-!
UNTESTED (not built by the author).

The tariff numerator as a numeric loop: `tariff_loop` is `tariff_masks` with the sum over the sixteen masks replaced by the
sum over `k < 16` of the mask with the bits of `k` (`LightMaskList.sum_masks`).  Together with the evaluators of the
fee tables this evaluates the mask sums from the definitions.  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1500000

namespace Sources

theorem tariff_loop (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L : ℕ) :
    ∑ r ∈ range 5, V_r R i q inc fst w E L r =
      ∑ r ∈ range 5, ∑ d : Fin 4,
        ∑ s ∈ range (populationSize w.k (fun t : Bool => if t then L else E) + 1),
          ∑ k ∈ range 16,
            if (d ∈ LightMaskList.maskOf k ∧ (fst = false ∨ (Partial.due inc d (LightMaskList.maskOf k)).Nonempty) ∧ (Partial.due inc d (LightMaskList.maskOf k)).card = r) then
              WideFinal.weight 5 (Event.width i) w.k (fun t : Bool => if t then L else E) q
                (q - (WideFinal.advance w E L).k) (E+L) s (Partial.due inc d (LightMaskList.maskOf k))
                (LightMaskList.maskOf k) *
                cachedUpper R q d (WideFinal.advance w E L) s (LightMaskList.maskOf k) r
            else 0 := by
  rw [tariff_masks]
  refine sum_congr rfl fun r _ => sum_congr rfl fun d _ => sum_congr rfl fun s _ => ?_
  exact LightMaskList.sum_masks _

#print axioms tariff_loop
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
