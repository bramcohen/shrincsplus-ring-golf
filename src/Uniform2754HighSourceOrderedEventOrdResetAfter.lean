import Uniform2754HighSourceOrderedEventOrdResetDepart
import Uniform2754HighSourceOrderedEventOrdResetRate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

/-- A positive observation after the pin suffices. A history consisting
only of misses since the pin is outside this comparison. -/
def seen (a t : ℕ) :=
  ∃ d, a ≤ d ∧ d < t ∧ (onS k x z d ∨ resolves k x z d)

theorem after_seen {a t : ℕ} (hr : Exposed k a H)
    (ht : t < 46) (ho : ¬onS k x z t) (hp : seen k x z a t) :
    Charges k x (sameLog k x H z t) t
      (if Event.width k * 2^t ≤ 1024 then 0 else 1/2048) := by
  split
  next hw => exact small_rates k x _ (log_off k x H z ho) hw
  obtain ⟨d,ha,hd,hh⟩ := hp
  have hne : ∀ s ≤ d, ¬ (¬onS k x z s ∧ quiet k x s t z) := by
    rintro s hs ⟨hn,hq⟩
    rcases hh with hs' | hr'
    · rcases hs.eq_or_lt with rfl|hlt
      · exact hn hs'
      have h := (hq (d-1) (by omega) (by omega)).2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
      exact h hs'
    exact (hq d hs hd).1 hr'
  rcases latest k x z ho with h | ⟨r,hu,h1,hq,hpos⟩
  · exact False.elim (hne 0 (Nat.zero_le d) h)
  have hl : a ≤ r := by
    by_contra h
    exact hne (r+1) (by omega) ⟨h1,hq⟩
  by_cases h0 : onS k x z r
  · exact departed k x H z (hr.later (hl.trans (Nat.le_succ r))) ht hu h0 h1 hq ho
  exact resolved_rate k x H z (hr.later hl) ht hu h0 h1 (hpos.resolve_left h0) hq ho

#print axioms after_seen
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
