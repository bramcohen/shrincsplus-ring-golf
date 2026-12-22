import Uniform2754LightThreeGroupedBill

/-! UNTESTED. Load three, stage five (menu index m = 1). The fitted menu at m = 1 is the fit of the stage-six
continuation cost of the menu at m = 0. With neutral bases at m = 0 that menu is below `groupMenu Lcap`
(`terminalPrice_three_grouped`, as in `three_bill_six`), so by `slice_mono` the continuation cost is at most the
grouped one, which the stage-six check `stage_six_three` bounds by the budget of any menu `p` passing its rows.
`fit_le` then puts the fitted menu below `p`, and `ticket_mono` and `prefix_mono` carry that to the stage-five
bill. No full chain evaluation. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

theorem advance_pos (i : Fin 3) (b q : ℕ) (hb : b < 11) :
    0 < 1000 * advanceUnit (Event.width i) b q 1 := by
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  have hd := (Paired.validUnit hu hb).1
  have hr : 0 < radix b := by unfold radix; split_ifs <;> decide
  unfold advanceUnit Paired.Duty.Numeric.scale
  positivity

theorem three_menu_one_le (base : Fin 3 → ℕ → Menu) (i : Fin 3) (p : Menu)
    (neutral : ∀ g, ∀ j < 4, base i 0 g j = S)
    (same : ∀ g, ∀ j < 4, p g j = max 1 (base i 1 g j))
    (rows : ∀ k ≤ 3, windowSlice 3 k (threeStageCheck (Event.width i) p) = true) :
    ∀ g j, ((three base).inputs 2).menus i 1 g j ≤ p g j := by
  have le0 : ∀ g j, ((three base).inputs 2).menus i 0 g j ≤ groupMenu Lcap g j := by
    change ∀ g j, FitMenu.chain (Event.width i) 3 ((three base).base i) Lthree 0 g j ≤ groupMenu Lcap g j
    rw [FitMenu.chain]
    refine FitMenu.fit_le (fun h w => Lthree h w * H 3)
      ((three_valid base).bases i 0 (by decide)) (by decide : 0 < 4000 * 2^144)
      (groupMenu Lcap) ?_ terminalPrice_three_grouped
    intro g j hj
    change groupMenu Lcap g j = max 1 (base i 0 g j)
    rw [groupMenu, if_pos hj, neutral g j hj, max_eq_right (by decide : 1 ≤ S)]
  have stage := stage_six_three (Event.width i) p rows
  change ∀ g j, FitMenu.chain (Event.width i) 3 ((three base).base i) Lthree 1 g j ≤ p g j
  rw [FitMenu.chain]
  refine FitMenu.fit_le _ ((three_valid base).bases i 1 (by decide)) (advance_pos i 6 3 (by omega)) p ?_ ?_
  · intro g j hj
    rw [same g j hj]
    rfl
  · intro h w hw
    have st := stage h w hw
    simp only [budget] at st
    have e : (1000 * advanceUnit (Event.width i) 6 3 1) * P 3 p h true w =
        1000 * (advanceUnit (Event.width i) 6 3 1 * P 3 p h true w) := by ring
    beta_reduce
    rw [e]
    refine le_trans (Nat.mul_le_mul_left 999 (sum_le_sum fun n _ => ?_)) st
    exact FitMenu.slice_mono le0 (Event.width i) 6 3 w h true n

theorem three_bill_five (base : Fin 3 → ℕ → Menu) (i : Fin 3) (p : Menu)
    (neutral : ∀ g, ∀ j < 4, base i 0 g j = S)
    (same : ∀ g, ∀ j < 4, p g j = max 1 (base i 1 g j))
    (rows : ∀ k ≤ 3, windowSlice 3 k (threeStageCheck (Event.width i) p) = true) :
    let A := (three base).inputs 2
    let u := Event.width i
    (A.bill 2 5 i.val).2 ≤ leastUnit
      (prefixAmount 3 (A.ordinary i 4) (A.wild i 4) (ticketPrice u 5 3 p),
        2^192 * advanceUnit u 5 3 (H 3)) (billWeight 2 i.val) (stagePair 5) := by
  intro A u
  have le1 := three_menu_one_le base i p neutral same rows
  simp only [TicketInputs.bill, autoBill]
  apply FitMenu.unit_mono
  rw [TicketInputs.ratio, dif_pos i.isLt]
  refine ⟨?_, rfl⟩
  change prefixAmount 3 (A.ordinary i 4) (A.wild i 4) (ticketPrice u 5 3 (A.menus i 1)) ≤
    prefixAmount 3 (A.ordinary i 4) (A.wild i 4) (ticketPrice u 5 3 p)
  exact FitMenu.prefix_mono _ _ _ (FitMenu.ticket_mono le1 u 5 3)

#print axioms advance_pos
#print axioms three_menu_one_le
#print axioms three_bill_five
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
