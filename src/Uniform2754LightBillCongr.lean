import Uniform2754LightChainCongr
import Uniform2754LightFittedLoad

/-! UNTESTED. A row probe may replace the full base table by just the
four occupancy factors at its own width through menu index 6-b. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

theorem bill_congr (F : FittedLoad) (r : Fin 3 → ℕ → Menu)
    (t : Fin 28) (b : ℕ) (i : Fin 3)
    (same : b ≠ 7 → ∀ n ≤ 6-b, ∀ g, ∀ j < 4, F.base i n g j = r i n g j) :
    (F.inputs t).bill t b i.val =
      (({ F with base := r } : FittedLoad).inputs t).bill t b i.val := by
  let G : FittedLoad := { F with base := r }
  have eq : (F.inputs t).ratio t b i.val = (G.inputs t).ratio t b i.val := by
    simp only [TicketInputs.ratio, dif_pos i.isLt]
    by_cases top : b = 7
    · simp only [ticketRatio, if_pos top, G, inputs, TicketInputs.ofGrid]
    have menu : (F.inputs t).menus i (6-b) = (G.inputs t).menus i (6-b) :=
      FitMenu.chain_congr (Event.width i) (t.val+1) (F.base i) (r i) F.last (6-b) (same top)
    by_cases root : b = 0
    · subst b
      change (F.inputs t).menus i 6 = (G.inputs t).menus i 6 at menu
      simp only [ticketRatio, if_neg top, if_true, Fin.eta, menu]
    · simp only [ticketRatio, if_neg top, if_neg root, Fin.eta, menu] <;> rfl
  change (F.inputs t).bill t b i.val = (G.inputs t).bill t b i.val
  simp only [TicketInputs.bill, autoBill, eq]

#print axioms bill_congr
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
