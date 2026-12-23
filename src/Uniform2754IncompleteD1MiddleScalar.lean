import Uniform2754IncompleteD1YoungFactor
import Mathlib.Tactic.FieldSimp

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem middleScalar (q c b a w d D price n : ℕ) (hd : d ≤ 132) :
    ((q-c).descFactorial a : ℚ) *
      (w / (2:ℚ)^d * (price / (2:ℚ)^48) * (drawFactor q (c+a) b / 2^D * n)) =
      drawFactor q c b / 2^(180+D) *
        ((if a ≤ b-c then w * 2^(132-d) * price * n else 0 : ℕ) : ℚ) := by
  rw [show ((q-c).descFactorial a : ℚ) *
      (w / (2:ℚ)^d * (price / (2:ℚ)^48) * (drawFactor q (c+a) b / 2^D * n)) =
      ((q-c).descFactorial a : ℚ) * drawFactor q (c+a) b *
        (w / 2^d * (price / 2^48) / 2^D * n) by ring,drawPush]
  by_cases h : a ≤ b-c
  · rw [if_pos h,if_pos h,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      pow_add,show (2:ℚ)^180 = 2^(132-d)*2^d*2^48 by
        rw [←pow_add,←pow_add,show 132-d+d+48 = 180 by omega]]
    field_simp
  simp [h]

#print axioms middleScalar
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
