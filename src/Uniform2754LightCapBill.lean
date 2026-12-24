import Uniform2754LightCapSlices
import Uniform2754LightCachedInvoice

/-! UNTESTED. Row seven needs no cache. Other rows need a single
width and no checks after their requested menu. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

theorem FitMenu.ratio_mono_at (u q : ℕ) (L : Window → ℕ) (p r : ℕ → Menu)
    (ordinary : ℕ → Window → ℕ) (wild : ℕ → ℕ → ℕ) (b : ℕ)
    (le : b ≠ 7 → ∀ g j, p (6-b) g j ≤ r (6-b) g j) :
    let x := ticketRatio u q L p ordinary wild b
    let y := ticketRatio u q L r ordinary wild b
    x.1 ≤ y.1 ∧ x.2 = y.2 := by
  by_cases top : b = 7
  · simp [ticketRatio, top]
  have pair := FitMenu.ratio_mono u q L (fun _ => p (6-b)) (fun _ => r (6-b))
    ordinary wild b (fun _ _ => le top)
  by_cases root : b = 0
  · subst b
    simpa only [ticketRatio, Nat.sub_zero, if_neg top, if_pos rfl, ↓reduceIte] using pair
  · simpa only [ticketRatio, if_neg top, if_neg root] using pair

theorem FittedLoad.bill_le_caps (F : FittedLoad) (t : Fin 28) (tags : FittedLoad.Tags)
    (b : ℕ) (i : Fin 3)
    (ok : b ≠ 7 → FitMenu.CapsThrough (Event.width i) (t.val+1)
      (F.base i) F.last (tags i) (6-b)) :
    ((F.inputs t).bill t b i.val).2 ≤ ((F.cachedInputs t tags).bill t b i.val).2 := by
  simp only [TicketInputs.bill, autoBill]
  apply FitMenu.unit_mono
  simp only [TicketInputs.ratio, dif_pos i.isLt]
  exact FitMenu.ratio_mono_at (Event.width i) (t.val+1) (F.inputs t).first
    ((F.inputs t).menus i) ((F.cachedInputs t tags).menus i)
    ((F.inputs t).ordinary i) ((F.inputs t).wild i) b
    (fun h => (ok h).bound (6-b) le_rfl)

#print axioms FittedLoad.bill_le_caps
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
