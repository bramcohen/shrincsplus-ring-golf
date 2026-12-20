import Uniform2754HighSourceOrderedEventOrdResetNearby

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

theorem narrow {a t : ℕ} (he : edge k x a z) (ho : ¬onS k x z (a+1))
    (ht : t ≤ a+10) : quiet k x (a+1) t z := by
  intro d hl hu
  have h := gap_for k x z (edge_gap k x z he ho) (d-(a+1))
  rw [Nat.add_sub_of_le hl] at h
  exact ⟨gap_miss k x z h (by omega),gap_off k x z (gap_step k x z h) (by omega)⟩

theorem narrow_log {a t : ℕ} (he : ∀ y, H y → edge k x a y)
    (ho : ¬onS k x z (a+1)) (ht : t ≤ a+10)
    (hq : quiet k x a t z) :
    probability (sameLog k x H z (a+1)) ≤ probability (sameLog k x H z t) := by
  apply probMono
  intro y hy
  exact extend_log k x H z hy (narrow k x y (he y hy.1) (log_off k x H z ho y hy) ht)
    (fun d hl hd => hq d (by omega) hd)

#print axioms narrow_log
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
