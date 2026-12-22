import Uniform2754IncompleteD1YoungPay

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def drawFactor (q c b : ℕ) : ℚ :=
  if c ≤ b then ((q-c).descFactorial (b-c) : ℚ) else 0

theorem drawChain (q c a n : ℕ) :
    ((q-c).descFactorial a : ℚ) * ((q-(c+a)).descFactorial n : ℚ) =
      ((q-c).descFactorial (a+n) : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.descFactorial_succ,Nat.cast_mul,←Nat.add_assoc,
      Nat.descFactorial_succ,Nat.cast_mul, mul_left_comm,ih,
      show q-(c+a)-n = q-c-(a+n) by omega]

theorem drawPush (q c b a : ℕ) :
    ((q-c).descFactorial a : ℚ) * drawFactor q (c+a) b =
      drawFactor q c b * (if a ≤ b-c then 1 else 0) := by
  unfold drawFactor
  by_cases h : c+a ≤ b
  · rw [if_pos h,if_pos (by omega : c ≤ b),if_pos (by omega : a ≤ b-c),mul_one,
      drawChain,show a+(b-(c+a)) = b-c by omega]
  rw [if_neg h,mul_zero]
  split <;> split <;> first | omega | simp

#print axioms drawPush
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
