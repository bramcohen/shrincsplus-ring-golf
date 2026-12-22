import Uniform2754LightThreeBillLe
import Uniform2754LightChainStep

/-! UNTESTED. Row four of the load-three bills: the fitted menu 1 is below `p1` (stage-six rows, as in
`three_menu_one_le`), and if `p2` passes the stage-five check against `p1` and agrees with the base, then
menu 2 is below `p2` by `FitMenu.chain_succ_le`, and `three_bill_le` bounds the row-four bill. The same
pattern continues for rows three, two and one. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

theorem three_bill_four (base : Fin 3 → ℕ → Menu) (i : Fin 3) (p1 p2 : Menu)
    (neutral : ∀ g, ∀ j < 4, base i 0 g j = S)
    (same1 : ∀ g, ∀ j < 4, p1 g j = max 1 (base i 1 g j))
    (rows : ∀ k ≤ 3, windowSlice 3 k (threeStageCheck (Event.width i) p1) = true)
    (same2 : ∀ g, ∀ j < 4, p2 g j = max 1 (base i 2 g j))
    (stage : Stage (Event.width i) 5 3 p2 p1) :
    (((three base).inputs 2).bill 2 4 i.val).2 ≤ leastUnit
      (prefixAmount 3 (((three base).inputs 2).ordinary i 3) (((three base).inputs 2).wild i 3)
        (ticketPrice (Event.width i) 4 3 p2),
        2^192 * advanceUnit (Event.width i) 4 3 (H 3)) (billWeight 2 i.val) (stagePair 4) := by
  have le1 := three_menu_one_le base i p1 neutral same1 rows
  have le2 : ∀ g j, ((three base).inputs 2).menus i 2 g j ≤ p2 g j := by
    change ∀ g j, FitMenu.chain (Event.width i) 3 ((three base).base i) Lthree 2 g j ≤ p2 g j
    exact FitMenu.chain_succ_le (Event.width i) 3 ((three base).base i) Lthree 1 p1 p2
      ((three_valid base).bases i 2 (by decide)) (advance_pos i 5 3 (by omega)) le1 stage
      (fun g j hj => same2 g j hj)
  exact three_bill_le base i 4 (by omega) (by omega) p2 le2

#print axioms three_bill_four
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
