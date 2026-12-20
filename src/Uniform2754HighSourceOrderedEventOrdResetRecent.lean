import Uniform2754HighSourceOrderedEventOrdResetNarrow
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

theorem recent {a t : ℕ} (hr : Exposed k a H) (hu : a < t) (ht : t < 46)
    (hn : t ≤ a+10) (ho : ¬onS k x z t) (hq : quiet k x a t z)
    (hp : (∀ y, H y → edge k x a y) ∨ (∀ y, H y → interior k x a y)) :
    Charges k x (sameLog k x H z t) t (2 / 2^(t-a+1)) := by
  rcases hp with he|hi
  · rw [show t-a+1 = t-(a+1)+1+1 by omega,pow_succ (2:ℚ) (t-(a+1)+1)]
    have eq : (2:ℚ)/(2^(t-(a+1)+1)*2) = 1/2^(t-(a+1)+1) := by ring
    rw [eq]
    apply transfer k x H z (hr.later (Nat.le_succ a)) hu ht (by omega) ho
    rw [mul_one]
    exact narrow_log k x H z he (hq _ le_rfl hu).2 hn hq
  apply transfer k x H z hr hu.le ht (by omega) ho
  exact cold_mass k x H z hr hu.le ht (fun y hy => interior_quiet k x y (hi y hy)) hq

#print axioms recent
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
