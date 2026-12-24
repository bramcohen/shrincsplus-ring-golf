import Uniform2754LightCachedInvoice

/-! UNTESTED. A single ticket needs one prefix of one tag table. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

theorem bill_eq_of_cached_prefix (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (b : ℕ) (i : Fin 3)
    (ok : b ≠ 7 → FitMenu.CacheThrough (Event.width i) (t.val+1)
      (F.base i) F.last (tags i) (6-b)) :
    (F.inputs t).bill t b i.val = (F.cachedInputs t tags).bill t b i.val := by
  have eq : (F.inputs t).ratio t b i.val = (F.cachedInputs t tags).ratio t b i.val := by
    simp only [TicketInputs.ratio, dif_pos i.isLt]
    by_cases top : b = 7
    · simp only [ticketRatio, if_pos top, inputs, cachedInputs, TicketInputs.ofGrid]
    have menu : (F.cachedInputs t tags).menus i (6-b) = (F.inputs t).menus i (6-b) :=
      (ok top).exact (6-b) le_rfl
    by_cases root : b = 0
    · subst b
      simp only [Nat.sub_zero] at menu
      simp only [ticketRatio, if_neg top, if_pos rfl, ↓reduceIte, menu] <;> rfl
    · simp only [ticketRatio, if_neg top, if_neg root, menu] <;> rfl
  simp only [TicketInputs.bill, autoBill, eq]

#print axioms bill_eq_of_cached_prefix
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
