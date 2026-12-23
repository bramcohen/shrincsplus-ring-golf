import Uniform2754LightFiniteMenu
import Uniform2754LightFittedLoad

/-! UNTESTED. A probe may choose any padding for unused groups and
columns. The finite comparison stops at the stage read by the bill. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

theorem bill_eq_of_finite (F : FittedLoad) (r : Fin 3 → ℕ → Menu)
    (t : Fin 28) (b : ℕ) (i : Fin 3)
    (same : b ≠ 7 → ∀ n ≤ 6-b, ∀ g < 6, ∀ j < 4, F.base i n g j = r i n g j) :
    (F.inputs t).bill t b i.val =
      (({ F with base := r } : FittedLoad).inputs t).bill t b i.val := by
  let G : FittedLoad := { F with base := r }
  have eq : (F.inputs t).ratio t b i.val = (G.inputs t).ratio t b i.val := by
    simp only [TicketInputs.ratio, dif_pos i.isLt]
    by_cases top : b = 7
    · simp only [ticketRatio, if_pos top, G, inputs, TicketInputs.ofGrid]
    have prices : P (t.val+1) ((F.inputs t).menus i (6-b)) =
        P (t.val+1) ((G.inputs t).menus i (6-b)) :=
      FitMenu.chain_price_eq (Event.width i) (t.val+1) (F.base i) (r i) F.last (6-b) (same top)
    by_cases root : b = 0
    · subst b
      simp only [Nat.sub_zero] at prices
      simp only [ticketRatio, if_neg top, if_true, Fin.eta, ticketRoot, ticketPrice, prices]
    · have key : ticketPrice (Event.width i) b (t.val+1) ((F.inputs t).menus i (6-b)) =
          ticketPrice (Event.width i) b (t.val+1) ((G.inputs t).menus i (6-b)) := by
        funext w
        simp only [ticketPrice, prices]
      simp only [ticketRatio, if_neg top, if_neg root, Fin.eta, key] <;> rfl
  change (F.inputs t).bill t b i.val = (G.inputs t).bill t b i.val
  simp only [TicketInputs.bill, autoBill, eq]

#print axioms bill_eq_of_finite
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
