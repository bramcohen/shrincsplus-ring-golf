import Uniform2754LightTicketTable
import Uniform2754LightTicketProjection
import Uniform2754LightTicketTiles
import Uniform2754LightSparsePass

/-! UNTESTED. The checker for each tile reads the small projected menu.
The final comparison uses only tile caps and the explicit denominator. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

theorem TicketInputs.bill_le_marked (A : TicketInputs) (t : Fin 28) (i : Fin 3)
    (b : ℕ) (lo : 0 < b) (hi : b < 7) (base : Menu) (data : ℕ → ℕ)
    (v : ℕ → ℕ → ℕ) (cap : ℕ)
    (low : ∀ g < 6, ∀ j < 4, A.menus i (6-b) g j = base g j)
    (checked : checkMarkedTags (A.menus i (6-b)) data = true)
    (tiles : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      prefixTile (t.val+1) (A.ordinary i (b-1)) (A.wild i (b-1))
        (FitMenu.sparsePass (Event.width i) b (t.val+1) (markedMenu base data) false false)
        k x ≤ v k x)
    (ok : rowOk (tileTotal (t.val+1) v, 2^192 * advanceUnit (Event.width i) b (t.val+1) (H (t.val+1)))
      (billWeight t i.val) (stagePair b) cap = true) :
    (A.bill t b i.val).2 ≤ cap := by
  let r : Fin 3 → ℕ → Menu := fun _ _ => markedMenu base data
  rw [A.interior_eq t b lo hi i r (markedMenu_same _ _ _ low checked)]
  refine TicketInputs.bill_le_of_tiles _ t i b lo v cap ?_ ?_
  · rw [FitMenu.sparsePass_ticket] at tiles
    simp only [if_neg (show b ≠ 7 by omega), r]
    exact tiles
  · simp only [TicketInputs.ratio, dif_pos i.isLt, ticketRatio,
      if_neg (show b ≠ 7 by omega), if_neg (show b ≠ 0 by omega)]
    exact ok

#print axioms TicketInputs.bill_le_marked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
