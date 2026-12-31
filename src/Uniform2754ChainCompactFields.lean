import Uniform2754ChainCompactTemplate
namespace Uniform2754.ChainCompact
open Finset _root_.Alias29.Radix _root_.Alias29.Integer
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1000
def fieldAt (bits word index : ℕ) : ℕ :=
 (word >>> (bits * index)) % 2^bits
theorem fieldAt_eq (bits word index : ℕ) :
  fieldAt bits word index = unpack (2^bits) word index := by
 unfold fieldAt
 rw [Nat.shiftRight_eq_div_pow,pow_mul]
 induction index generalizing word with
 | zero => simp [unpack]
 | succ i ih => rw [unpack,←ih,Nat.div_div_eq_div_mul,pow_succ']
def spread (f : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => spread f n + (f n <<< (480*n))
theorem spread_eq (f : ℕ → ℕ) (n : ℕ) : spread f n = encode B n f := by
 induction n with
 | zero => simp [spread,encode]
 | succ n ih =>
   rw [spread,ih,Nat.shiftLeft_eq,pow_mul]
   unfold encode
   rw [sum_range_succ]
   rfl
def inflate (u : ℕ) := spread (fun i => fieldAt 21 u (min 48 i)) 66
theorem inflate_eq (u : ℕ) : inflate u = wide 20 u := by
 rw [inflate,spread_eq]
 unfold wide
 congr 1
 funext i
 rw [fieldAt,Nat.shiftRight_eq_div_pow]
 rfl
#print axioms inflate_eq
end Uniform2754.ChainCompact
