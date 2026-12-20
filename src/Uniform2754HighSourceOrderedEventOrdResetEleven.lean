import Uniform2754HighSourceOrderedEventOrdResetBoundary
import Uniform2754HighSourceOrderedEventOrdResetCold
import Uniform2754HighSourceOrderedEventOrdResetTransfer
import Uniform2754HighSourceOrderedEventOrdResetInterior

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

theorem eleven {a t : ℕ} (hr : Exposed k a H) (hu : t = a+11) (ht : t < 46)
    (ho : ¬onS k x z t) (hq : quiet k x a t z)
    (hp : (∀ y, H y → edge k x a y) ∨ (∀ y, H y → interior k x a y)) :
    Charges k x (sameLog k x H z t) t (1/1024) := by
  rcases hp with he|hi
  · let B := sameLog k x H z (a+1)
    have hb : Exposed k (a+1) B :=
      exposed k x H z (hr.later (Nat.le_succ a)) (by omega)
    have h0 : ∀ y, B y → quiet k x (a+1) (a+1+3) y := by
      intro y hy
      exact quiet_gap k x y (edge_gap k x y (he y hy.1)
        (log_off k x H z (hq a le_rfl (by omega)).2 y hy))
    have eq : sameLog k x B z t = sameLog k x H z t := by
      funext y
      exact propext ⟨fun h => ⟨h.1.1,h.2⟩,
        fun h => ⟨log_prefix k x H z h (by omega : a+1 ≤ t),h.2⟩⟩
    rw [← eq]
    have hm := cold_mass k x B z hb (by omega : a+1 ≤ t) ht h0
      (fun d hl hd => hq d (by omega) hd)
    have h := transfer k x B z hb (by omega) ht (by omega) ho hm
    rw [show t-(a+1) = 10 by omega] at h
    norm_num at h ⊢
    exact h
  have hm := cold_mass k x H z hr (by omega : a ≤ t) ht
    (fun y hy => interior_quiet k x y (hi y hy)) hq
  have hm' : probability (sameLog k x H z a) ≤ probability (sameLog k x H z t)*4 := by
    linarith [probNN (sameLog k x H z t)]
  have h := transfer k x H z hr (by omega) ht (by omega) ho hm'
  rw [show t-a = 11 by omega] at h
  norm_num at h ⊢
  exact h

#print axioms eleven
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
