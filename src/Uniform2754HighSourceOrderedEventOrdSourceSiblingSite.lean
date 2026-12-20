import Uniform2754HighSourceOrderedEventOrdSourceLanding

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple
open Cover Paths

theorem sibling_flip (f : FrameOf) (p : ℕ) (b : Bool) :
    sibling (2*p+(f.turnBit b).toNat) = 2*p+(f.turnBit (!b)).toNat := by
  cases h : f.reverse <;> cases b <;> simp [sibling,FrameOf.turnBit,h] <;> omega

theorem sibling_site (u : Fin 3) (r : Ticket) (j g : ℕ) :
    (firstFrame u r j).atSite (g+1) (Sibling (Event.path u r) (j+1+g))
      (sibling (targetChild u r j g)) := by
  have h := (firstFrame u r j).stepSite (target_location u r j g)
    ((firstFrame u r j).turnBit (!(Event.path u r).dir (j+1+g)))
  rw [unturn] at h
  unfold targetChild Sibling
  rw [prefix_next,sibling_flip]
  push_cast at h ⊢
  exact h

#print axioms sibling_site
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
