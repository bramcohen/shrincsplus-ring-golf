import Alias29BinCodec
import Alias29TripleSum
namespace Alias29.Integer
open Finset Radix Convolve
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 70000
theorem dotLimit (a : Kernel) {v : ℕ} (hv : narrow v) (s r : ℕ) :
    dot a (unpack B v) s r ≤ (∑ j, a j)*2^240 := by
  rw [dot,sum_mul]
  exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hv.2 _ (lt_of_le_of_lt (min_le_left 65 _) (by decide))).le
theorem sizeLimit {a : Kernel} {v : ℕ} (hv : narrow v) (h : ∑ j, a j ≤ 2^140) :
    size a v ≤ 2^387 := by
  have t (i : Fin 83) : unpack B v (knots i) ≤ 2^240 :=
    (hv.2 _ (lt_of_le_of_lt (min_le_left 65 _) (by decide))).le
  refine (Nat.mul_le_mul h (sum_le_sum (fun j _ => t j))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  decide +kernel
theorem scaleLimit {p x n : ℕ} {f : ℕ → ℕ}
    (e : ∀ r < 65, unpack B x r = f (r+1)) (h : ∀ r, f r ≤ n*2^240)
    (hp : p*n ≤ 2^216) (r : ℕ) (hr : r < 65) :
    unpack B (p*x) r = p*f (r+1) ∧ p*f (r+1) ≤ 2^456 := by
  have aux (i : ℕ) : p*f i ≤ 2^456 := by
    refine (Nat.mul_le_mul_left p (h i)).trans ?_
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ hp).trans (by decide +kernel)
  rw [scaleAt,e r hr]
  · exact ⟨rfl,aux _⟩
  · intro i hi
    rw [e i (by omega)]
    exact (aux _).trans_lt (by decide +kernel)
theorem lanePlus (a : Kernel) {v s : ℕ} (hv : narrow v) (hs : s ≤ 6)
    (h : ∑ j, a j ≤ 2^140) (r : ℕ) (hr : r<65) :
    unpack B (lane (18-s+1) (reversed B a*B+0) (Integer.padded v)) r =
      dot a (unpack B v) s (r+1) := by
  rw [←readDot a v s r hv.1 hs hr ((sizeLimit hv h).trans_lt (by decide +kernel))]
  simp only [lane,Nat.shiftRight_eq_div_pow,add_zero,mul_right_comm (reversed B a) B,
    Nat.mul_add,mul_one,pow_add]
  rw [show 2^W=B by rfl,Nat.mul_div_mul_right _ _ (by decide : 0 < B)]
#print axioms lanePlus
end Alias29.Integer
