import Uniform2754LightThreeFive
import Uniform2754LightThreeReducedTotal

/-! UNTESTED. Row five of the exact load-three total (`threeUnits base 5 i`, which `threeTotal_eq` sums) is
at most the stage-five least unit built from any supplied menu `p` that passes the stage-six rows. This is
`three_bill_five` transported along `reducedThree = inputs 2` (neutral bases). No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

theorem reducedThree_eq (base : Fin 3 → ℕ → Menu)
    (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S) :
    reducedThree base = (three base).inputs 2 := by
  unfold reducedThree inputs
  apply congrArg (TicketInputs.ofGrid 2 (three base).cuts (three base).first)
  funext i
  apply FitMenu.threeMenus_eq
  intro g j hj
  change max 1 (base i 0 g j) = S
  rw [neutral i g j hj, max_eq_right (by decide : 1 ≤ S)]

theorem threeUnits_five_le (base : Fin 3 → ℕ → Menu) (i : Fin 3) (p : Menu)
    (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S)
    (fit : ∀ g, ∀ j < 4, p g j = max 1 (base i 1 g j))
    (rows : ∀ k ≤ 3, windowSlice 3 k (threeStageCheck (Event.width i) p) = true) :
    threeUnits base 5 i ≤ leastUnit
      (prefixAmount 3 (((three base).inputs 2).ordinary i 4) (((three base).inputs 2).wild i 4)
        (ticketPrice (Event.width i) 5 3 p),
        2^192 * advanceUnit (Event.width i) 5 3 (H 3)) (billWeight 2 i.val) (stagePair 5) := by
  have h := three_bill_five base i p (neutral i) fit rows
  unfold threeUnits
  rw [if_neg (by decide), if_neg (by decide), reducedThree_eq base neutral]
  exact h

#print axioms reducedThree_eq
#print axioms threeUnits_five_le
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
