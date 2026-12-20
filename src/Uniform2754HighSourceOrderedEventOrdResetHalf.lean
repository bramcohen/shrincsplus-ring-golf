import Uniform2754HighSourceOrderedEventOrdResetSurvive
import Uniform2754HighSourceOrderedEventOrdResetLate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

theorem retained {a n : ℕ} (hr : Exposed k a H) (hn : 3 ≤ n) (ht : a+n ≤ 46)
    (h0 : ∀ s, H s → quiet k x a (a+3) s) :
    probability H ≤ probability (survive k x H a n) + probability H * loss n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have he : survive k x H a 3 = H := funext fun y =>
      propext ⟨fun h => h.1,fun h => ⟨h,h0 _ h⟩⟩
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (probNN _) initial)
  | succ n hn ih =>
    have hs := survive_step k x H hr hn (by omega : a+n < 46)
    have hm := mul_le_mul_of_nonneg_left (loss_step n) (probNN H)
    rw [mul_add] at hm
    exact (ih (by omega)).trans ((add_le_add hs le_rfl).trans
      (by rw [add_assoc,add_comm (probability H * (rateAfter n + rateAfter n * (1/2)))]
          exact add_le_add le_rfl hm))

theorem quiet_half {a n : ℕ} (hr : Exposed k a H) (hn : 3 ≤ n) (ht : a+n ≤ 46)
    (h0 : ∀ s, H s → quiet k x a (a+3) s) :
    probability H ≤ probability (survive k x H a n) * 2 := by
  have hh := mul_le_mul_of_nonneg_left (loss_le (by omega : n ≤ 46)) (probNN H)
  linarith only [retained k x H hr hn ht h0,hh]

#print axioms quiet_half
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
