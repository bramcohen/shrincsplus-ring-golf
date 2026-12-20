import Uniform2754HighSourceOrderedEventOrdResetLog

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

/-- A telescoping upper bound on contacts after three quiet turns. -/
def loss (n : ℕ) : ℚ := 3/8 - 3/2^n + n * (3/4096)

theorem initial : 0 ≤ loss 3 := by norm_num [loss]

theorem loss_le {n : ℕ} (h : n ≤ 46) : loss n ≤ 1/2 := by
  have he : (n : ℚ) ≤ 46 := by exact_mod_cast h
  unfold loss
  linarith [show (0 : ℚ) ≤ 3/2^n by positivity]

theorem loss_step (n : ℕ) :
    loss n + (rateAfter n + rateAfter n * (1/2)) ≤ loss (n+1) := by
  have hr : rateAfter n ≤ 1/2^n + 1/2048 := by
    rcases le_total n 11 with h|h
    · rw [rateAfter_small h]
      exact le_add_of_nonneg_right (by norm_num)
    apply (rateAfter_floor h).trans
    exact (show (1 : ℚ)/2^11 = 1/2048 by norm_num).trans_le
      (le_add_of_nonneg_left (by positivity))
  have hv : (3 : ℚ)/2^(n+1) = 3/2^n * (1/2) := by
    rw [pow_succ]
    ring
  unfold loss
  rw [hv,Nat.cast_add,Nat.cast_one]
  rw [show (3 : ℚ)/2^n = 3*(1/2^n) by ring]
  linarith only [hr]

#print axioms loss_step
#print axioms loss_le
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
