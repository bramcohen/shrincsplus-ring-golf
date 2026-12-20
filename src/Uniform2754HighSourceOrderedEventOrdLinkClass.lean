import Uniform2754HighSourceOrderedEventOrdDrawScale
import Uniform2754HighSourceOrderedEventOrdSlicePast

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (b : Fin 11) (x z : Ticket)

/-- Partition helper tickets by their complete resolution and site
membership history up to entry. The current rank is unrestricted. -/
def historyHelper : Helper where
  rank := fun _ => True
  keep := sameLog k x (fun _ => True) z (4*b.val)
  pattern := fun _ => false
  companion := decide (onS k x z (4*b.val))

theorem history_ready : readyFree k x b (historyHelper k b x z) := by
  refine ⟨⟨fun _ _ _ => Iff.rfl,⟨fun _ _ => trivial,?_⟩,?_⟩,fun _ _ => Iff.rfl⟩
  · intro w hw y hy
    refine ⟨trivial,?_,?_⟩
    · exact fun t ht => (hy.2.1 t ht).trans (hw.2.1 t ht)
    exact fun t ht => (hy.2.2 t ht).trans (hw.2.2 t ht)
  intro y hy
  change decide (onS k x y (4*b.val)) = decide (onS k x z (4*b.val))
  simp only [hy.2.2 _ le_rfl]

#print axioms history_ready
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
