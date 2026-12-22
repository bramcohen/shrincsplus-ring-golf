import Uniform2754IncompleteD1SeedIdleSum
import Uniform2754IncompleteD1SeedWait
import Uniform2754IncompleteD1SlotStart

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

def seedNext (r : Row) (w : ℕ) (f : State → ℚ) : ℚ :=
  (∑ c ∈ range (r.lanes+1),
    ((∑ j ∈ range (r.lanes+1), seedIdlePay r w c j f) / 2^28 / ((r.lanes-c).factorial : ℚ) +
     ∑ k ∈ range (r.lanes+1), seedWaitPay r w c k f)) / (r.lanes.factorial : ℚ)

theorem seedAdvance {r : Row} {b w : ℕ} (ok : seedFits r b = true) (pad : b+124 ≤ w)
    (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64)
    (hq : r.lanes ≤ 28) (lo : 4 < r.last) (hi : r.last < 8)
    (p : Price) (f : State → ℚ) :
    slotValue r w (slotSeed r w) (step p r 4 f) = seedNext r w f := by
  rw [slotValue,seedNext,sum_comm]
  apply congrArg (· / (r.lanes.factorial:ℚ))
  apply sum_congr rfl
  intro c hc
  rw [←seedIdleSum ok hq (by omega : b+58 ≤ w) lo hi p f c (Nat.le_of_lt_succ (mem_range.mp hc)),
    sum_div,←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [fifthStep (by omega) (by omega) lo p _ _ (fifthReset lo hi c k) rfl rfl,
    mul_add,seedWaitEq ok pad hu hq lo hi p f c k (Nat.le_of_lt_succ (mem_range.mp hk)),
    div_mul_eq_mul_div]
  rfl

#print axioms seedAdvance
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
