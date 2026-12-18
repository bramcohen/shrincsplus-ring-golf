import Alias29IntegerDigits
namespace Alias29.Integer
open Finset Radix
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 65000
theorem repeated (n z : ℕ) (h : n=6 ∨ n=11 ∨ n=65) :
    encode B n (fun _ => z) = z * ((B^n-1)/(B-1)) := by
  unfold encode
  rw [←mul_sum]
  congr 1
  rcases h with rfl|rfl|rfl <;> decide +kernel
theorem paddedEq (x : ℕ) (hx : x < B^66) :
    padded x = Convolve.padded B (unpack B x) := by
  let f := fun i : ℕ => unpack B x (min 65 (i-6))
  have e : Convolve.padded B (unpack B x) = encode B 83 f := by
    exact Fin.sum_univ_eq_sum_range (fun i => f i * B^i) 83
  have lo : encode B 6 f = encode B 6 (fun _ => x%B) := by
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    simp [f,show i-6=0 by omega,unpack]
  have mid : encode B 66 (fun i => f (6+i)) = x := by
    refine Eq.trans ?_ (fit x hx)
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp only [f,show min 65 (6+i-6)=i by omega]
  have top : x/B^65 < B := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < B^65)]
    rw [←pow_succ']
    exact hx
  have last : (fun i => f (72+i)) = fun _ => x/B^65 := by
    funext i
    simp only [f,show min 65 (72+i-6)=65 by omega,Radix.field,Nat.mod_eq_of_lt top]
  rw [e,show 83=72+11 by rfl,joinDigits,last,show 72=6+66 by rfl,joinDigits,mid,lo,
    repeated _ _ (by decide),repeated _ _ (by decide)]
  unfold padded
  rw [Nat.mul_comm 6 W,Nat.mul_comm 72 W,shifted,shifted,Nat.shiftRight_eq_div_pow,
    Nat.mul_comm 65 W,pow_mul]
  rfl
#print axioms paddedEq
end Alias29.Integer
