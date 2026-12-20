import Uniform2754HighSourceOrderedEventOrdPositiveWindow
import Uniform2754HighSourceOrderedEventOrdNegativeRelease

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (r s : ℕ)

def afterResolution (t : ℕ) :=
  if t ≤ s+10 then resolved k x H r s else released k x (resolved k x H r s) s t

theorem reset_rates (hx : Exposed k r H) (ho : ∀ y, H y → ¬onS k x y r)
    {t : ℕ} (hr : r < t) (hu : s+10 ≤ t) (ht : t < 46) :
    Charges k x (afterResolution k x H r s t) t (1/2048) := by
  have he := resolved_exposed k x H r s hx ho (hr.trans ht)
  have h := reset_off k x H r s ho
  unfold afterResolution
  split
  · have e : t = s+10 := by omega
    subst t
    exact off_rates k x _ h (ten_law k _ s he ht.le) (he.later (by omega)) ht
  exact released_rates k x _ s he h (by omega) ht

#print axioms reset_rates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
