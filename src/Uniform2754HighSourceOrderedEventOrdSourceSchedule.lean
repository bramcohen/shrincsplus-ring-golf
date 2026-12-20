import Uniform2754HighSourceOrderedEventOrdSourceClock
import Uniform2754HighSourceOrderedEventOrdSourceDay

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def schedule (c : Code.Clock) (a : Code.Site) (v : Fin 4 → ℕ) : Marker.Schedule :=
  fun d => if c.tick d.val ≤ c.j then idle
    else day a (c.g d.val) (v d) (c.free d.val)

def Targets (c : Code.Clock) (a : Code.Site) (v : Fin 4 → ℕ) :=
  ∀ d : Fin 4, c.j < c.tick d.val → Compatible a.tc a.G (c.g d.val) (v d)

theorem schedule_enclosed (c : Code.Clock) (a : Code.Site) (v : Fin 4 → ℕ)
    (hv : Targets c a v) (d : Fin 4) (u : Units (2^48)) (hz : u.low = 0)
    (ha : c.rate d.val a false ≤ u.resolve) (hb : c.rate d.val a true ≤ u.arrive) :
    (schedule c a v d).Encloses (u.rate (by decide)) := by
  unfold schedule
  split
  · exact ⟨(u.rate (by decide)).resolve_nn,(u.rate (by decide)).arrive_nn,
      by simp [Units.rate,hz,idle]⟩
  next h =>
    simp only [Code.Clock.rate,if_neg (show ¬ c.tick d.val < c.j by omega),
      if_neg (show c.tick d.val ≠ c.j by omega)] at ha hb
    exact day_enclosed a _ _ _ (hv d (by omega)) u hz ha hb

#print axioms schedule_enclosed
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
