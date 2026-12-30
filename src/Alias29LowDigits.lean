import Alias29SizeTest
import Alias29Rescale
import TrioCross
namespace Alias29.Integer
open Finset Radix
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 70000
theorem low_eq : lowMask = Radix.mask W 66 240 := by
  decide +kernel
theorem wordSmall {v : ℕ} (h : fitsWord v) : v < B^66 := by
  unfold fitsWord at h
  rw [←h]
  exact Nat.and_le_right.trans_lt (show lowMask < B^66 by decide +kernel)
theorem digitSmall {v : ℕ} (h : fitsWord v) (i : ℕ) (hi : i < 66) :
    unpack B v i < 2^240 := by
  unfold fitsWord at h
  have m : unpack B lowMask i = 2^240-1 := by
    rw [low_eq]
    exact maskEntry W 66 240 i hi
  rw [Radix.field,B,←pow_mul,←Nat.shiftRight_eq_div_pow] at m ⊢
  rw [←h,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow,m,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)
#print axioms digitSmall
end Alias29.Integer
