import Uniform2754HighSourceOrderedEventOrdBinomialStep
import Uniform2754HighSourceOrderedEventOrdProbeSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def countPay (m : ℕ) (v F : ℕ → ℚ) := ∑ j ∈ range (m+1), v j * F j

theorem countPay_step (m : ℕ) (t u : ℚ) (v w F : ℕ → ℚ) (hv : v (m+1) = 0)
    (hw : ∀ j ≤ m+1, w j = t * v j + u * (if j = 0 then 0 else v (j-1))) :
    countPay (m+1) w F =
      t * countPay m v F + u * countPay m v (fun j => F (1+j)) := by
  unfold countPay
  have he : (∑ j ∈ range (m+1+1), w j * F j) =
      ∑ j ∈ range (m+1+1), (t * v j + u * (if j = 0 then 0 else v (j-1))) * F j := by
    apply sum_congr rfl
    intro j hj
    rw [hw j (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [he]
  simp only [add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  rw [shift_pay,sum_range_succ (n := m+1) (f := fun j => v j * F j),hv,zero_mul,add_zero]

theorem binPay_step (m : ℕ) (t u : ℚ) (F : ℕ → ℚ) :
    countPay (m+1) (binWeight t u (m+1)) F =
      t * countPay m (binWeight t u m) F +
      u * countPay m (binWeight t u m) (fun j => F (1+j)) :=
  countPay_step m t u _ _ F (binWeight_top t u m) (binWeight_step t u m)

#print axioms binPay_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
