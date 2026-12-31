import Uniform2754ChainCompactEndRows
namespace Uniform2754.ChainCompact.End
open _root_.Alias29.Radix
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 140000
structure Layout where
 offsets : ℕ
 stream : ℕ
def offsetAt (d : Layout) (i : ℕ) := 8 * fieldAt 8 d.offsets i
def fieldSize (d : Layout) (i : ℕ) := offsetAt d (i+1) - offsetAt d i
def getAt (d : Layout) (p i : ℕ) :=
 ((d.stream >>> (offsetAt d 13 * p + offsetAt d i)) % 2^fieldSize d i) % 2^160
def assemble (bits : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => assemble bits f n + (f n <<< (bits*n))
theorem assemble_eq (bits n : ℕ) (f : ℕ → ℕ) :
  assemble bits f n = encode (2^bits) n f := by
 induction n with
 | zero => simp [assemble,encode]
 | succ n ih =>
   rw [assemble,ih,Nat.shiftLeft_eq,pow_mul]
   unfold encode
   rw [Finset.sum_range_succ]
def cellAt (d : Layout) (p : ℕ) := assemble 160 (getAt d p) 13 % 2^2080
def expand (n : ℕ) (d : Layout) := assemble 2080 (cellAt d) (first n (n+1))
theorem fit (bits n : ℕ) (f : ℕ → ℕ) (h : ∀ i, f i < 2^bits) :
  assemble bits f n < 2^(bits*n) := by
 induction n with
 | zero => simp [assemble]
 | succ n ih =>
   rw [assemble,Nat.shiftLeft_eq,Nat.mul_succ,pow_add,mul_comm (2^(bits*n))]
   have g := Nat.mul_le_mul_right (2^(bits*n)) (h n)
   rw [Nat.succ_mul] at g
   omega
end Uniform2754.ChainCompact.End
