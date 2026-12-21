import Uniform2754IncompleteD1RateLimit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem priceLimit (t : ℕ) (last : Bool) (ms : List ℕ) :
    rankPrice t last ms ≤ 2^52 := by
  unfold rankPrice
  split
  · exact show unit ≤ 2^52 by decide
  let b := t / 4
  let fail := if last then 2^(t%4) else 0
  let d := wordCount b ^ (ms.length+1)
  have pos : 0 < d := by
    apply Nat.pow_pos
    unfold wordCount
    split
    · decide
    split <;> decide
  have bound := Nat.mul_le_mul_right unit (countLimit b fail ms)
  change _ ≤ 16 * d * unit at bound
  rw [Nat.mul_right_comm 16 d unit] at bound
  change _ ≤ 2^52 * d at bound
  unfold ceilDiv
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
  change (rankCount b fail ms).toNat * unit + d - 1 < 2^52 * d + d
  omega

#print axioms priceLimit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
