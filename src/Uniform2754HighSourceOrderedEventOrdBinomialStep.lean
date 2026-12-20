import Uniform2754HighSourceOrderedEventOrdRankMixPower

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (t u : ℚ)

/-- Coefficient of degree j in (t + u z)^m, including the zero
coefficient outside the support. -/
def binWeight (m j : ℕ) : ℚ := (m.choose j : ℚ) * t^(m-j) * u^j

theorem binWeight_top (m : ℕ) : binWeight t u m (m+1) = 0 := by
  simp [binWeight]

theorem binWeight_step (m j : ℕ) (hj : j ≤ m+1) :
    binWeight t u (m+1) j = t * binWeight t u m j +
      u * (if j = 0 then 0 else binWeight t u m (j-1)) := by
  cases j with
  | zero => simp [binWeight,pow_succ,mul_comm]
  | succ j =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    by_cases he : j = m
    · subst j
      rw [binWeight_top]
      simp [binWeight,pow_succ,mul_comm]
    unfold binWeight
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ,
      show m-j = (m-(j+1))+1 by omega,pow_succ,pow_succ]
    ring

#print axioms binWeight_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
