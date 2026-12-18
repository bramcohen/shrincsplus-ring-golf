import Uniform2754ChainCompactTemplate
namespace Uniform2754.ChainCompact
open Finset _root_.Alias29.Radix _root_.Alias29.Integer
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1000

/-- Use one right shift and a mask per field. -/
def fieldAt (bits word index : ℕ) : ℕ :=
  (word >>> (bits * index)) % 2^bits

theorem fieldAt_eq (bits word index : ℕ) :
    fieldAt bits word index = unpack (2^bits) word index := by
  unfold fieldAt
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  induction index generalizing word with
  | zero => simp [unpack]
  | succ i ih => rw [unpack,←ih,Nat.div_div_eq_div_mul,pow_succ']

theorem read_field (bits n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i < 2^bits)
    (i : ℕ) (hi : i < n) : fieldAt bits (encode (2^bits) n f) i = f i := by
  rw [fieldAt_eq]
  exact extract _ (by positivity) _ _ h _ hi

def readTag (chunk index : ℕ) := fieldAt 53 chunk index % 2^52

theorem read_tag (n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i < 2^52)
    (i : ℕ) (hi : i < n) :
    readTag (encode (2^53) n (fun j => f j + 2^52)) i = f i := by
  unfold readTag
  rw [read_field 53 n _ (fun j hj => by have := h j hj; omega) i hi,
      Nat.add_mod_right,Nat.mod_eq_of_lt (h i hi)]

theorem read_shape (u : ℕ → ℕ) (h : ∀ i < 49, u i < 2^21)
    (i : ℕ) : template 20 (encode (2^21) 49 u) i = u (min 48 i) := by
  have e := read_field 21 49 u h (min 48 i) (by omega)
  rw [fieldAt,Nat.shiftRight_eq_div_pow] at e
  exact e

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

#print axioms read_tag
#print axioms read_shape
#print axioms inflate_eq
end Uniform2754.ChainCompact
