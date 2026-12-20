import Uniform2754HighSourceOrderedEventOrdResetAfter
import Uniform2754HighSourceOrderedEventOrdResetHalf

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

/-- After eleven dates the ordinary rate applies to every history if
the first three dates following exposure cannot produce contacts. -/
theorem rejoin {a t : ℕ} (hr : Exposed k a H) (hu : a+11 ≤ t) (ht : t < 46)
    (h0 : ∀ y, H y → quiet k x a (a+3) y) (ho : ¬onS k x z t) :
    Charges k x (sameLog k x H z t) t
      (if Event.width k * 2^t ≤ 1024 then 0 else 1/2048) := by
  by_cases h : seen k x z a t
  · exact after_seen k x H z hr ht ho h
  split
  next hw => exact small_rates k x _ (log_off k x H z ho) hw
  have hq : quiet k x a t z := by
    intro d hl hd
    refine ⟨fun hp => h ⟨d,hl,hd,Or.inr hp⟩,?_⟩
    rcases (show d+1 ≤ t from hd).eq_or_lt with he|he
    · exact he.symm ▸ ho
    exact fun h' => h ⟨d+1,by omega,he,Or.inl h'⟩
  let B := sameLog k x H z a
  have hb : Exposed k a B := exposed k x H z hr (by omega)
  apply half_rates k x B hb hu ht _ (fun _ hy => log_prefix k x H z hy (by omega))
    _ (exposed k x H z (hr.later (by omega)) ht.le) (log_off k x H z ho)
  have hm := quiet_half k x B hb (by omega : 3 ≤ t-a) (by omega)
    (fun y hy => h0 y hy.1)
  apply hm.trans
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply probMono
  intro y hy
  have hy' := hy.2
  rw [Nat.add_sub_of_le (by omega : a ≤ t)] at hy'
  exact extend_log k x H z hy.1 hy' hq

#print axioms rejoin
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
