import Uniform2754LightThreeTickets
import Uniform2754LightFittedThree
import Uniform2754LightMenuBill

/-! UNTESTED. At load three the four terminal slopes are all S. Pay the
two nonzero groups directly instead of evaluating the fitted tag search. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

theorem three_bill_six (base : Fin 3 → ℕ → Menu) (i : Fin 3)
    (neutral : ∀ g, ∀ j < 4, base i 0 g j = S) :
    let A := (three base).inputs 2
    let u := Event.width i
    (A.bill 2 6 i.val).2 ≤ leastUnit
      (prefixAmount 3 (A.ordinary i 5) (A.wild i 5) (threeInterior u),
        2^192 * advanceUnit u 6 3 (H 3)) (billWeight 2 i.val) (stagePair 6) := by
  intro A u
  have le : ∀ g j, A.menus i 0 g j ≤ groupMenu Lcap g j := by
    change ∀ g j, FitMenu.chain u 3 ((three base).base i) Lthree 0 g j ≤ groupMenu Lcap g j
    rw [FitMenu.chain]
    refine FitMenu.fit_le (fun h w => Lthree h w * H 3)
      ((three_valid base).bases i 0 (by decide)) (by decide : 0 < 4000 * 2^144)
      (groupMenu Lcap) ?_ terminalPrice_three_grouped
    intro g j hj
    change groupMenu Lcap g j = max 1 (base i 0 g j)
    rw [groupMenu, if_pos hj, neutral g j hj, max_eq_right (by decide : 1 ≤ S)]
  simp only [TicketInputs.bill, autoBill]
  apply FitMenu.unit_mono
  rw [TicketInputs.ratio, dif_pos i.isLt]
  refine ⟨?_, rfl⟩
  change prefixAmount 3 (A.ordinary i 5) (A.wild i 5) (ticketPrice u 6 3 (A.menus i 0)) ≤
    prefixAmount 3 (A.ordinary i 5) (A.wild i 5) (threeInterior u)
  rw [prefixAmount_congr 3 (A.ordinary i 5) (A.wild i 5) _ _ (threeInterior_eq u)]
  exact FitMenu.prefix_mono _ _ _ (FitMenu.ticket_mono le u 6 3)

#print axioms three_bill_six
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
