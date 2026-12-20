import Uniform2754HighSourceOrderedEventOrdResetNearby
import Uniform2754HighSourceOrderedEventOrdResetRejoin

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

theorem edge_rate {a t : ℕ} (hr : Exposed k a H) (hu : a+12 ≤ t) (ht : t < 46)
    (he : ∀ y, H y → edge k x a y) (ho : ¬onS k x z t) :
    Charges k x (sameLog k x H z t) t
      (if Event.width k * 2^t ≤ 1024 then 0 else 1/2048) := by
  by_cases hon : onS k x z (a+1)
  · exact after_seen k x H z hr ht ho ⟨a+1,by omega,by omega,Or.inl hon⟩
  let B := sameLog k x H z (a+1)
  have hb : Exposed k (a+1) B :=
    exposed k x H z (hr.later (Nat.le_succ a)) (by omega)
  have hq : ∀ y, B y → quiet k x (a+1) (a+1+3) y := by
    intro y hy
    exact quiet_gap k x y (edge_gap k x y (he y hy.1) (log_off k x H z hon y hy))
  have eq : sameLog k x B z t = sameLog k x H z t := by
    funext y
    exact propext ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨log_prefix k x H z h (by omega : a+1 ≤ t),h.2⟩⟩
  rw [← eq]
  exact rejoin k x B z hb (by omega) ht hq ho

#print axioms edge_rate
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
