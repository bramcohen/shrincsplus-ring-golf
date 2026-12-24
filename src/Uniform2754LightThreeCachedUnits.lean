import Uniform2754LightThreeTags
import Uniform2754LightThreeReducedTotal
import Uniform2754LightCachedInvoice

/-! UNTESTED. The two special rows have direct formulas. All remaining
rows need only successor tags through the queried menu. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

theorem threeUnits_cached (base : Fin 3 → ℕ → Menu) (tags : Tags) (b : ℕ) (hb : b < 6)
    (i : Fin 3) (neutral : ∀ g, ∀ j < 4, base i 0 g j = S)
    (ok : FitMenu.ThreeCache (Event.width i) ((three base).base i) (tags i) (6-b)) :
    threeUnits base b i = (((three base).cachedInputs 2 tags).bill 2 b i.val).2 := by
  have norm : ∀ g, ∀ j < 4, (three base).base i 0 g j = S := by
    intro g j hj
    change max 1 (base i 0 g j) = S
    rw [neutral g j hj, max_eq_right (by decide : 1 ≤ S)]
  have menu : ((three base).cachedInputs 2 tags).menus i (6-b) =
      (reducedThree base).menus i (6-b) := by
    change FitMenu.cached ((three base).base i) (tags i) (6-b) =
      FitMenu.threeMenus (Event.width i) ((three base).base i) (6-b)
    rw [FitMenu.threeMenus_eq _ _ norm]
    exact ok.exact norm (6-b) (by omega) le_rfl
  have top : b ≠ 7 := by omega
  have eq : (reducedThree base).ratio 2 b i.val = ((three base).cachedInputs 2 tags).ratio 2 b i.val := by
    simp only [TicketInputs.ratio, dif_pos i.isLt]
    by_cases root : b = 0
    · subst b
      simp only [Nat.sub_zero] at menu
      simp only [ticketRatio, if_neg top, if_pos rfl, ↓reduceIte, menu] <;> rfl
    · simp only [ticketRatio, if_neg top, if_neg root, menu] <;> rfl
  simp only [threeUnits, if_neg top, if_neg (show b ≠ 6 by omega), TicketInputs.bill, autoBill, eq]

#print axioms threeUnits_cached
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
