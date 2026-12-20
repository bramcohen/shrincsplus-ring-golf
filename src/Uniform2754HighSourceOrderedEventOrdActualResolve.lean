import Uniform2754HighSourceOrderedEventOrdActualLast
import Uniform2754HighSourceOrderedEventOrdPositiveRetained

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

theorem log_resolution (hr : ranksOnly H) (b : Prop)
    {r t : ℕ} (hw : ∀ y, H y → (Event.digits x r ≤ Event.digits y r ↔ b))
    (ht : t < 46) (hu : r < t) (h0 : ¬onS k x z r)
    (h1 : ¬onS k x z (r+1)) (hp : resolves k x z r) (hq : quiet k x (r+1) t z)
    (ho : ¬onS k x z t) :
    Charges k x (sameLog k x H z t) t (1/2048) := by
  let B := sameLog k x H z r
  let s := if b then r else r+1
  have he : Exposed k r B := log_exposed k x H z hr (by omega)
  have hb : ∀ y, B y → ¬onS k x y r := log_off k x H z h0
  have hi : ∀ y, sameLog k x H z t y → resolved k x B r s y := by
    intro y h
    refine ⟨log_prefix k x H z h hu.le,(h.2.1 r hu).mpr hp,?_⟩
    simp only [s,hw y h.1]
  have hlo : ∀ y, afterResolution k x B r s t y → sameLog k x H z t y := by
    intro y hy
    have ha : resolved k x B r s y := by
      unfold afterResolution at hy
      split at hy
      · exact hy
      exact hy.1
    have hs : r ≤ s := by unfold s; split <;> omega
    apply extend_log k x H z _ _ hq
    · refine ⟨ha.1.1,?_,?_⟩
      · intro d hd
        by_cases e : d = r
        · subst d
          exact iff_of_true ha.2.1 hp
        exact ha.1.2.1 d (by omega)
      intro d hd
      by_cases e : d = r+1
      · subst d
        exact iff_of_false (reset_stays_off k x B r s hb ha (by omega) (by omega)) h1
      exact ha.1.2.2 d (by omega)
    intro d hl hdt
    by_cases h : d < s+10
    · exact reset_inert k x B r s hb ha hl h
    rw [afterResolution,if_neg (by omega)] at hy
    exact released_misses k x _ (reset_off k x B r s hb) hy (by omega) hdt
  have hc := positive_rates k x B r s he hb hu ht _ hlo hi
    (log_exposed k x H z hr ht.le) (log_off k x H z ho)
  split at hc
  · obtain ⟨hres,harr⟩ := hc
    have hn := probNN (sameLog k x H z t)
    constructor <;> linarith
  exact hc

#print axioms log_resolution
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
