import Uniform2754ChainBinsFastResult
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Uniform2754.Small.Digits
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 50000
def commonPair (n k t m center free : ℕ) (on : Bool) :=
 decode n on (field72 center (m/2)) ^ k * decode n on (field72 free (m/2)) ^ t
def sharedProduct (n k t l r m center free : ℕ) (on : Bool) :=
 let a := field72 center (m/2)
 if 0 < k ∧ (if on then a else a%2^48) = 0 then (0:ℤ) else
 commonPair n k t m center free on *
  (if l=0 then 1 else decode n on (field72 free (8*slotRole r+m/2)) ^ l)
theorem sharedProductEq (n k t l r m center free : ℕ) (on : Bool) :
  sharedProduct n k t l r m center free on =
   product9 n on (read9 center free r m) k t l := by
 have z (a : ℕ) (h : (if on then a else a%2^48) = 0) : decode n on a = 0 := by
  cases on with
  | true => simp only [if_true] at h; rw [h];simp [decode]
  | false =>
    simp only [Bool.false_eq_true,if_false] at h
    have h1 : a % 2^24 = 0 := by omega
    have h2 : a / 2^24 % 2^24 = 0 := by omega
    rw [decode,h1,h2]; simp
 simp only [sharedProduct,product9,read9,commonPair]
 by_cases h : 0 < k ∧ (if on then field72 center (m/2) else field72 center (m/2)%2^48) = 0
 · rw [if_pos h,z _ h.2,zero_pow (Nat.ne_of_gt h.1),zero_mul,zero_mul]
 rw [if_neg h]
 by_cases e : l=0
 · rw [if_pos e,e,pow_zero]
 rw [if_neg e]
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
