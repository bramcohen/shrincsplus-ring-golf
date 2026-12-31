import Uniform2754ChainRepairGapAge

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.GapReceipt
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000

def clockAge (t r : ℕ) := min 4 ((t-1)/4 - (r-1)/4)
def clockBase (c a : ℕ) := if 4 ≤ a ∨ (3 ≤ a ∧ 2 ≤ c) then 1 else 2
def clockOuter (c a : ℕ) :=
  if a < 3 then 8 else if a < 4 ∧ c = 0 then 4 else clockBase c a
def clockFee (c a : ℕ) (d : ℤ) :=
  let x := clockBase c a * priorFee d
  if d.natAbs ≥ 2 then min x (clockOuter c a) else x

theorem clock_next (t r : ℕ) (hr : 1 ≤ r) (ht : r ≤ t) :
    clockAge (t+1) r =
      min 4 (clockAge t r + if (t-1)%4 = 3 then 1 else 0) := by
  unfold clockAge
  split <;> omega

theorem clock_price (t r : ℕ) (d : ℤ) (hr : 1 ≤ r) :
    tagFee t r d = clockFee ((t-1)%4) (clockAge t r) d := by
  have base : baseFee t r = clockBase ((t-1)%4) (clockAge t r) := by
    unfold baseFee clockBase clockAge
    dsimp only
    repeat' split
    all_goals omega
  have outer : outerFee t r = clockOuter ((t-1)%4) (clockAge t r) := by
    unfold outerFee clockOuter
    dsimp only
    rw [base]
    unfold clockAge
    repeat' split
    all_goals omega
  unfold tagFee clockFee
  rw [base, outer]

theorem clock_rate {n : ℕ} (i : ℕ) (U C : Finset (Fin n))
    (r : Fin n → ℕ) (d : Fin n → ℤ) (a : Fin n) (hr : 1 ≤ r a) :
    tagRate i U C r d a =
      if a ∈ C then 2 else if a ∈ U then 1 else
        (clockFee (i%4) (clockAge (i+1) (r a)) (d a) : ℚ) := by
  unfold tagRate
  rw [clock_price (i+1) (r a) (d a) hr, Nat.add_sub_cancel]

#print axioms clock_next
#print axioms clock_price
#print axioms clock_rate

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.GapReceipt
