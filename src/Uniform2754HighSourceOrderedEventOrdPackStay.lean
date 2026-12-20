import Uniform2754HighSourceOrderedEventOrdWinLoss

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable (k : Fin 3) (a : ℕ) (p : Phase) (S : Res)

def arrival (t : ℕ) : ℕ := if Event.width k * 2^t ≤ 1024 then 0 else 1

def retained (d : Fin 4) : ℕ :=
  2048 - arrival k (a+d.val) * (if S d = true ∧ p ≠ some d then 3 else 1)

theorem rate_eq (t : ℕ) :
    dailyRate k t = (arrival k t : ℚ) / 2048 := by
  unfold dailyRate arrival
  split <;> norm_num

theorem stay_eq (d : Fin 4) :
    stay k a p S d = (retained k a p S d : ℚ) / 2048 := by
  unfold stay retained dailyRate arrival
  split_ifs <;> norm_num

theorem retained_limit (d : Fin 4) :
    retained k a p S d + arrival k (a+d.val) ≤ 2048 := by
  unfold retained arrival
  split_ifs <;> decide

#print axioms stay_eq
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
