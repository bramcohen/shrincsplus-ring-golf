import Uniform2754IncompleteD1SevenWait

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (foldNatSum)
set_option Elab.async false
set_option exponentiation.threshold 512

theorem sevenCollect {r : Row} {book : SevenBook} {b : ℕ}
    (ready : SevenReady r book) (hl : r.last = 7) (hq : r.lanes ≤ 28)
    (hb : b ≤ r.lanes) (w h : ℕ) :
    seedNext r w (sevenTail r (b,h)) =
      ((if min b 1 = h then sevenTotal r book w b else 0 : ℕ) : ℚ) /
        2^470 / ((r.lanes-b).factorial : ℚ) / (r.lanes.factorial : ℚ) := by
  rw [seedNext,sevenTotal,foldNatSum]
  apply congrArg (· / (r.lanes.factorial : ℚ))
  have splitSum (f : ℕ → ℕ) :
      ((if min b 1 = h then ∑ i ∈ range (r.lanes+1), f i else 0 : ℕ) : ℚ) =
        ∑ i ∈ range (r.lanes+1), ((if min b 1 = h then f i else 0 : ℕ) : ℚ) := by
    by_cases good : min b 1 = h <;> simp [good,Nat.cast_sum]
  rw [splitSum,sum_div,sum_div]
  apply sum_congr rfl
  intro c _
  rw [foldNatSum,splitSum,sum_div,sum_div,sum_div,sum_div,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [div_right_comm _ ((2:ℚ)^28),sevenIdleScale ready hl hq le hb,
    sevenWaitScale ready hl hq le hb]
  split
  · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  simp

#print axioms sevenCollect
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
