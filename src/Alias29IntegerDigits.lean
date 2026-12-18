import Alias29IntegerAdjusted
import Alias29Convolve
import Alias29FieldOps
namespace Alias29.Integer
open Finset Radix
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 60000
theorem summed (f : ℕ → ℕ) (n : ℕ) : summ f n = ∑ i ∈ range n, f i := by
  induction n <;> simp [summ,sum_range_succ, *]
theorem shifted (v n : ℕ) : v <<< (W*n) = v * B^n := by
  rw [Nat.shiftLeft_eq,B,pow_mul]
theorem asDigits (f : ℕ → ℕ) (n : ℕ) : digits f n = encode B n f := by
  unfold encode
  induction n <;> simp [digits,shifted,sum_range_succ, *]
theorem readLane (n x v r : ℕ) (hr : r < 65) :
    unpack B (lane n x v) r = unpack B (x*v) (n+r) := by
  rw [lane,clipEntry _ _ _ _ hr]
  exact shiftEntry W _ _ _
theorem joinDigits (m n : ℕ) (f : ℕ → ℕ) :
    encode B (m+n) f = encode B m f + encode B n (fun j => f (m+j)) * B^m := by
  rw [encode,encode,encode,sum_range_add,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add,mul_comm (B^m),mul_assoc]
theorem repr (n x : ℕ) :
    encode B n (unpack B x) + x/B^n * B^n = x := by
  induction n generalizing x with
  | zero => simp [encode]
  | succ n ih =>
    rw [add_comm n 1,joinDigits,pow_add,pow_one,←Nat.div_div_eq_div_mul]
    have he : (fun i => unpack B x (1+i)) = unpack B (x/B) := by
      funext i;rw [add_comm,unpack]
    rw [he,mul_comm B (B^n),←mul_assoc,add_assoc,←add_mul,ih]
    simp [encode,unpack,mul_comm,Nat.mod_add_div]
theorem fit (x : ℕ) (hx : x < B^66) : encode B 66 (unpack B x) = x := by
  simpa only [Nat.div_eq_of_lt hx,zero_mul,add_zero] using repr 66 x
theorem reverseRow (f : ℕ → ℕ) :
    digits (fun j => f (11-j)) 12 = Convolve.reversed B (fun j => f j.val) := by
  rw [asDigits,encode,Convolve.reversed,pack]
  simp only [Convolve.flipAt]
  trans ∑ j ∈ range 12, f j * B^(11-j)
  · rw [← Finset.sum_range_reflect (fun j => f j * B^(11-j)) 12]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show 11-(12-1-i)=i by omega]
  exact (Fin.sum_univ_eq_sum_range (fun j => f j * B^(11-j)) 12).symm
#print axioms fit
end Alias29.Integer
