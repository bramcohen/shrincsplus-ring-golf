import Uniform2754LightThreeBillLe
import Uniform2754LightThreeFive

/-! UNTESTED. All load-three ticket rows `1 ≤ b < 7` at once: for a stored chain `r` of menus for width `i`
agreeing with the fitted bases on the first four columns, with `r 0` the grouped terminal menu and each
`Stage` check passing, `FitMenu.chain_le` puts every fitted menu below `r`, and `three_bill_le` turns that into
the row bound with `p = r (6-b)`. This replaces the one-stage-at-a-time wiring of `three_bill_four`.
No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

theorem three_menus_le_chain (base : Fin 3 → ℕ → Menu) (i : Fin 3) (r : ℕ → Menu)
    (zero : r 0 = groupMenu Lcap)
    (same : ∀ m ≤ 6, ∀ g, ∀ j < 4, r m g j = ((three base).base i) m g j)
    (steps : ∀ m < 6, Stage (Event.width i) (7-(m+1)) 3 (r (m+1)) (r m)) :
    ∀ m ≤ 6, ∀ g j, ((three base).inputs 2).menus i m g j ≤ r m g j := by
  have h := FitMenu.chain_le i 3 ((three base).base i) r Lthree
    (fun m hm => (three_valid base).bases i m (by omega)) same
    (by rw [zero]; exact terminalPrice_three_grouped) steps
  exact h

theorem three_bills_of_chain (base : Fin 3 → ℕ → Menu) (i : Fin 3) (r : ℕ → Menu)
    (zero : r 0 = groupMenu Lcap)
    (same : ∀ m ≤ 6, ∀ g, ∀ j < 4, r m g j = ((three base).base i) m g j)
    (steps : ∀ m < 6, Stage (Event.width i) (7-(m+1)) 3 (r (m+1)) (r m))
    (b : ℕ) (b1 : 1 ≤ b) (b7 : b < 7) :
    (((three base).inputs 2).bill 2 b i.val).2 ≤ leastUnit
      (prefixAmount 3 (((three base).inputs 2).ordinary i (b-1)) (((three base).inputs 2).wild i (b-1))
        (ticketPrice (Event.width i) b 3 (r (6-b))),
        2^192 * advanceUnit (Event.width i) b 3 (H 3)) (billWeight 2 i.val) (stagePair b) :=
  three_bill_le base i b b1 b7 (r (6-b))
    (three_menus_le_chain base i r zero same steps (6-b) (by omega))

#print axioms three_menus_le_chain
#print axioms three_bills_of_chain
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
