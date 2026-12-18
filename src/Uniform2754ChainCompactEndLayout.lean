import Uniform2754ChainCompactEndRows
namespace Uniform2754.ChainCompact.End
open _root_.Alias29.Radix
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 140000

/-- All 13 column widths are rounded up to bytes. The 14 offsets fit
individually in one byte for rows of at most 255 bytes. -/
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

theorem cell_read (d : Layout) (p i : ℕ) (hi : i < 13) :
    fieldAt 160 (cellAt d p) i = getAt d p i := by
  have h (i : ℕ) : getAt d p i < 2^160 := Nat.mod_lt _ (by decide)
  have r : assemble 160 (getAt d p) 13 < 2^2080 := fit 160 13 _ h
  rw [cellAt,Nat.mod_eq_of_lt r,assemble_eq]
  exact read_field 160 13 _ (fun j _ => h j) _ hi

theorem direct_read (n : ℕ) (d : Layout) (a b i : ℕ) (hab : a+b ≤ n) (hi : i < 13) :
    row n (expand n d) a b i = getAt d (pos n a b) i := by
  have hp : pos n a b < first n (n+1) := by
    simpa only [pos,add_zero] using before n a b (n+1) 0 hab (by omega)
  rw [row,rawAt,expand,assemble_eq,
    read_field 2080 _ (cellAt d) (fun j _ => Nat.mod_lt _ (by decide)) _ hp,cell_read _ _ _ hi]

#print axioms direct_read
end Uniform2754.ChainCompact.End
