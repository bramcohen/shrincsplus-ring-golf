import Uniform2754LightThreeExactCost
import Uniform2754LightThreeTickets
import Uniform2754LightFittedThree

/-! UNTESTED. Keep the numerator and denominator unchanged so that
this reduction can be used before rounding or summing the bills. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def threeRatioSix (base : Fin 3 → ℕ → Menu) (i : Fin 3) :=
  let A := (three base).inputs 2
  (prefixAmount 3 (A.ordinary i 5) (A.wild i 5) (threeInterior (Event.width i)),
    2^192 * advanceUnit (Event.width i) 6 3 (H 3))

theorem threeRatioSix_eq (base : Fin 3 → ℕ → Menu) (i : Fin 3)
    (neutral : ∀ g, ∀ j < 4, base i 0 g j = S) :
    ((three base).inputs 2).ratio 2 6 i.val = threeRatioSix base i := by
  let A := (three base).inputs 2
  let u := Event.width i
  have norm : ∀ g, ∀ j < 4, (three base).base i 0 g j = S := by
    intro g j hj
    change max 1 (base i 0 g j) = S
    rw [neutral g j hj, max_eq_right (by decide : 1 ≤ S)]
  have amount : prefixAmount 3 (A.ordinary i 5) (A.wild i 5) (ticketPrice u 6 3 (A.menus i 0)) =
      prefixAmount 3 (A.ordinary i 5) (A.wild i 5) (threeInterior u) := by
    apply prefixAmount_congr
    intro w hw
    rw [ticketPrice_eq, recordPrice_eq, slicedPass, threeInterior, lightSumTo_eq]
    refine sum_congr rfl fun n _ => ?_
    exact FitMenu.three_cost_eq _ norm u 6 w false false n hw
  rw [TicketInputs.ratio, dif_pos i.isLt]
  exact congrArg (fun z : ℕ => (z, 2^192 * advanceUnit u 6 3 (H 3))) amount

#print axioms threeRatioSix_eq
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
