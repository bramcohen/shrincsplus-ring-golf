import Uniform2754HighSourceOrderedEventOrdSourcePaymentCode

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def idle : Marker.Rate := ⟨0,0,0,le_rfl,le_rfl,le_rfl,by norm_num⟩

def day (a : Code.Site) (g v : ℕ) (free : Bool) : Marker.Rate :=
  if a.age ≤ g ∧ (g ≤ a.age+10 ∨ free = true) then realized v a.x (g-a.age)
  else idle

theorem day_enclosed (a : Code.Site) (g v : ℕ) (free : Bool)
    (hc : Compatible a.tc a.G g v)
    (u : Units (2^48)) (hz : u.low = 0)
    (ha : a.rate g free false ≤ u.resolve) (hb : a.rate g free true ≤ u.arrive) :
    (day a g v free).Encloses (u.rate (by decide)) := by
  unfold day
  split
  next h =>
    by_cases hu : g ≤ a.age+10
    · exact enclose hc a.x _ (by omega) u hz
        ((payment_le_rate a g h.1 hu free false).trans ha)
        ((payment_le_rate a g h.1 hu free true).trans hb)
    have hf := h.2.resolve_left hu
    have hl := Nat.lt_of_not_ge hu
    apply late_enclose v a.x _ (by omega) u hz
    · simpa [Code.Site.rate,hl,hf] using ha
    · simpa [Code.Site.rate,hl,hf] using hb
  exact ⟨(u.rate (by decide)).resolve_nn,(u.rate (by decide)).arrive_nn,
    by simp [Units.rate,hz,idle]⟩

#print axioms day_enclosed
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
