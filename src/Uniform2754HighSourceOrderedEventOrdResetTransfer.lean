import Uniform2754HighSourceOrderedEventOrdResetHazard

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

theorem transfer {a t : ℕ} (hr : Exposed k a H) (hu : a ≤ t) (ht : t < 46)
    (hn : t-a ≤ 11) (ho : ¬onS k x z t) {w : ℚ}
    (hm : probability (sameLog k x H z a) ≤ probability (sameLog k x H z t) * w) :
    Charges k x (sameLog k x H z t) t (w / 2^(t-a+1)) := by
  have hb := exposed k x H z hr (by omega)
  obtain ⟨h1,h2⟩ := hazard k x _ hb hu ht _ (fun _ hy => log_prefix k x H z hy hu)
    (log_off k x H z ho)
  rw [rateAfter_small hn] at h1 h2
  have he := mul_le_mul_of_nonneg_right hm (by positivity : (0:ℚ) ≤ 1/2^(t-a))
  constructor
  · apply (h1.trans he).trans
    rw [pow_succ (2:ℚ) (t-a)]
    exact le_of_eq (by ring)
  apply h2.trans
  apply le_trans (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℚ) ≤ 1/2))
  rw [pow_succ (2:ℚ) (t-a)]
  exact le_of_eq (by ring)

theorem untouched {a t : ℕ} (hr : Exposed k a H) (hu : a ≤ t) (ht : t < 46)
    (hn : t-a ≤ 11) (ho : ¬onS k x z t) (hq : quiet k x a t z)
    (h0 : ∀ y, H y → quiet k x a t y) :
    Charges k x (sameLog k x H z t) t (1 / 2^(t-a+1)) := by
  apply transfer k x H z hr hu ht hn ho
  rw [mul_one]
  exact probMono fun y hy => extend_log k x H z hy (h0 y hy.1) hq

#print axioms untouched
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
