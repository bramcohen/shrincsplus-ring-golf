import Uniform2754HighSourceOrderedEventOrdSourceCellSlots
import Uniform2754HighSourceOrderedEventOrdSourceEntryOff

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
variable (k : Fin 3) (r : Ticket) (j age x t : ℕ) (s : Ticket)

def pinnedCell : Helper where
  rank := occupied k r j (age,x)
  keep := sameLog k r (occupied k r j (age,x)) s t
  pattern := fun _ => false
  companion := decide (onS k r s t)

theorem pinned_log :
    logEvent k r (occupied k r j (age,x)) (pinnedCell k r j age x t s).keep t := by
  refine ⟨fun _ h => h.1,?_⟩
  intro z hz y hy
  exact ⟨hy.1,fun d hd => (hy.2.1 d hd).trans (hz.2.1 d hd),
    fun d hd => (hy.2.2 d hd).trans (hz.2.2 d hd)⟩

theorem pinned_pos (h : occupied k r j (age,x) s) :
    0 < probability (pinnedCell k r j age x t s).keep :=
  inhabited_pos s ⟨h,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem pinned_off (ha : age ≤ 6) (hx : x ≤ 64) (hj : j ≤ t+3)
    (h : t ≤ j ∨ ¬onS k r s t) :
    ∀ y, (pinnedCell k r j age x t s).keep y → ¬onS k r y t := by
  intro y hy
  rcases h with ht|ho
  · exact entry_off k r y j age x t ha hx ht hj hy.1
  exact fun he => ho ((hy.2.2 t le_rfl).mp he)

#print axioms pinned_log
#print axioms pinned_pos
#print axioms pinned_off
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
