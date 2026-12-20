import Uniform2754HighSourceOrderedEventOrdSourceSiblingSite
import Uniform2754HighSourceOrderedEventOrdSourceGeometry

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple
open Cover Paths

theorem sibling_flight (u : Fin 3) (r : Ticket) (j g a i : ℕ)
    (p : Contacts.Path) (h : p.site (j+1+g+1) = Sibling (Event.path u r) (j+1+g)) :
    ∃ z < 2^(first a g+i),
      (firstFrame u r j).atSite (a+(level a g+i))
        (p.site (j+1+a+(level a g+i)))
        (↑(sibling (targetChild u r j g)*2^(first a g+i)+z : ℕ)) := by
  have hs := sibling_site u r j g
  rw [←h] at hs
  have he := Reentry.Ordinary2754.Triple.flight hs (first a g+i)
  have hi := indices a g i
  rw [show g+1+(first a g+i) = a+(level a g+i) by omega,
    show j+1+g+1+(first a g+i) = j+1+a+(level a g+i) by omega] at he
  exact ⟨_,small _ _,he⟩

#print axioms sibling_flight
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
