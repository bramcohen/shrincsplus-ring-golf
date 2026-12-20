import Uniform2754HighSourceOrderedEventOrdSourceLanding
import Uniform2754HighSourceTriple
import Uniform2754HighSourceOrderedEventBStatus

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple

theorem pin_off (u : Fin 3) (r : Ticket) (j age x : ℕ) (ha : age ≤ 9)
    (hx : x ≤ 1024) (s : Ticket) (h : occupied u r j (age,x) s) :
    ¬onS u r s (j+1+age) := by
  intro he
  have ht := target_location u r j age
  have hp : 2^age ≤ (512 : ℕ) := Nat.pow_le_pow_right (by decide) ha
  have hn := small age (turned (firstFrame u r j) (Event.path u r) (j+1) age)
  unfold occupied at h
  dsimp only at h
  unfold onS at he
  rw [he] at h
  unfold FrameOf.atSite Geometry.same at h ht
  unfold prefixValue at ht
  omega

#print axioms pin_off
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
