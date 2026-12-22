import Uniform2754LightThreeFive

/-! UNTESTED. Generic row bound for the load-three bills: for a ticket row `b` with `1 ≤ b < 7`, if the fitted
menu `6-b` is below a supplied menu `p`, the row's bill is at most the least unit built from `p`. This is
`three_bill_five` with the stage left abstract; the premise `le` is obtained stage by stage from
`FitMenu.chain_succ_le`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000

namespace FittedLoad

theorem three_bill_le (base : Fin 3 → ℕ → Menu) (i : Fin 3) (b : ℕ) (b1 : 1 ≤ b) (b7 : b < 7)
    (p : Menu)
    (le : ∀ g j, ((three base).inputs 2).menus i (6-b) g j ≤ p g j) :
    (((three base).inputs 2).bill 2 b i.val).2 ≤ leastUnit
      (prefixAmount 3 (((three base).inputs 2).ordinary i (b-1)) (((three base).inputs 2).wild i (b-1))
        (ticketPrice (Event.width i) b 3 p),
        2^192 * advanceUnit (Event.width i) b 3 (H 3)) (billWeight 2 i.val) (stagePair b) := by
  simp only [TicketInputs.bill, autoBill]
  apply FitMenu.unit_mono
  rw [TicketInputs.ratio, dif_pos i.isLt, ticketRatio, if_neg (by omega), if_neg (by omega)]
  exact ⟨FitMenu.prefix_mono _ _ _ (FitMenu.ticket_mono le (Event.width i) b 3), rfl⟩

#print axioms three_bill_le
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
