import Uniform2754IncompleteD1SeedIdle

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

def seedIdlePay (r : Row) (w c j : ℕ) (f : State → ℚ) :=
  (seedPlain r w c j : ℚ) * f (quietState c j 0 []) +
    (seedDiag r w c j : ℚ) * f (quietState c j 1 [])

theorem seedIdleSum {r : Row} {b w : ℕ} (ok : seedFits r b = true)
    (hq : r.lanes ≤ 28) (pad : b+58 ≤ w) (lo : 4 < r.last) (hi : r.last < 8)
    (p : Price) (f : State → ℚ) (c : ℕ) (hc : c ≤ r.lanes) :
    (∑ k ∈ range (r.lanes+1), (digit w c (slotSeed r w k) : ℚ) *
      binomial k (fifthIdle p r f (jumpOut r c k))) =
      (∑ j ∈ range (r.lanes+1), seedIdlePay r w c j f) / 2^28 := by
  have col (k : ℕ) (hk : k ∈ range (r.lanes+1)) :
      (digit w c (slotSeed r w k) : ℚ) * binomial k (fifthIdle p r f (jumpOut r c k)) =
        ∑ j ∈ range (r.lanes+1), (↑(k.choose j * digit w c (seedLive r w k)) : ℚ) *
          f (quietState c j (quietBit 4 k 0 j) []) / 2^28 := by
    have le := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [binomial,mul_sum]
    refine (sum_congr rfl (fun j _ => seedIdleTerm ok hq pad lo hi p f c k j le)).trans ?_
    apply sum_subset (range_mono (by omega))
    intro j _ off
    have h := mt mem_range.mpr off
    rw [Nat.choose_eq_zero_of_lt (by omega : k < j),zero_mul,Nat.cast_zero,zero_mul,zero_div]
  rw [sum_congr rfl col,sum_comm,sum_div]
  apply sum_congr rfl
  intro j hj
  rw [←sum_div]
  exact congrArg (· / (2:ℚ)^28) (seedSplit ok hq pad (Nat.le_of_lt_succ (mem_range.mp hj)) hc
    (fun bit => f (quietState c j bit [])))

#print axioms seedIdleSum
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
