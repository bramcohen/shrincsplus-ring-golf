import Uniform2754HighSourceOrderedEventOrdNegativeRelease
import Uniform2754HighSourceOrderedEventInert

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (r : ℕ)

/-- The event H already records leaving the target between r and r+1. -/
def afterDeparture (t : ℕ) :=
  if t ≤ r+11 then H else released k x H (r+1) t

theorem departure_rates (hx : Exposed k (r+1) H)
    (hp : ∀ y, H y → onS k x y r ∧ ¬onS k x y (r+1))
    {t : ℕ} (hu : r+11 ≤ t) (ht : t < 46) :
    Charges k x (afterDeparture k x H r t) t (1/2048) := by
  have ho : ∀ y, H y → ¬onS k x y (r+1+10) := by
    intro y hy
    obtain ⟨h0,h1⟩ := hp y hy
    exact (departed_inertRA k x h0 h1 (r+10) (by omega) le_rfl).2
  unfold afterDeparture
  split
  · have e : t = r+1+10 := by omega
    subst t
    exact off_rates k x H ho (ten_law k H (r+1) hx ht.le) (hx.later (by omega)) ht
  exact released_rates k x H (r+1) hx ho (by omega) ht

#print axioms departure_rates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
