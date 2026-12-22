import Uniform2754LightThreeBillsChain
import Uniform2754LightRootCapCheck

/-! UNTESTED. Root row (`b = 0`) of the load-three bills. If chain menu five is below a stored upper menu
`r i 5` (`three_menus_le_chain`) and the 24 division-free root cap checks pass against it, then
`FitMenu.root_le_of_caps` bounds the root numerator by the one of `rootMenu (base 6) hits`, and `unit_mono`
carries it to the bill's least unit. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

theorem three_bill_zero (base : Fin 3 → ℕ → Menu) (i : Fin 3) (r : ℕ → Menu) (hits : ℕ → ℕ)
    (zero : r 0 = groupMenu Lcap)
    (same : ∀ m ≤ 6, ∀ g, ∀ j < 4, r m g j = ((three base).base i) m g j)
    (steps : ∀ m < 6, Stage (Event.width i) (7-(m+1)) 3 (r (m+1)) (r m))
    (checked : FitMenu.checkRootCaps (Event.width i) 3 (((three base).base i) 6) (r 5) hits = true) :
    (((three base).inputs 2).bill 2 0 i.val).2 ≤ leastUnit
      (ticketRoot (Event.width i) 3 (rootMenu (((three base).base i) 6) hits),
        (Event.width i)^3 * advanceUnit (Event.width i) 0 3 (H 3)) (billWeight 2 i.val) (stagePair 0) := by
  have le5 := three_menus_le_chain base i r zero same steps 5 (by omega)
  simp only [TicketInputs.bill, autoBill]
  apply FitMenu.unit_mono
  rw [TicketInputs.ratio, dif_pos i.isLt, ticketRatio, if_neg (by omega), if_pos rfl]
  refine ⟨?_, rfl⟩
  exact FitMenu.root_le_of_caps (Event.width i) 3 ((three base).base i) Lthree (r 5) hits le5 checked

#print axioms three_bill_zero
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
