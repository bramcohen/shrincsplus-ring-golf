import Alias29Rv
import Uniform2752DrawDiv

/-! The product and the dividend may each use 144 bits. Their difference
is nonnegative and below twice the modulus, hence below 2^113. The low
128 bits therefore suffice even when the intermediate product wraps. -/

namespace Alias29.U2752.DrawResidual
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2752.CountScreen (newNX)
open Uniform2752.CountScreen.Draw

def words (hi lo : Word) := hi.toNat * 2^64 + lo.toNat

theorem low_words (lo mid hi : Word) :
    words mid lo = (assemble lo mid hi).toNat % 2^128 := by
  rw [assemble, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt,
    BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt mid.isLt, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq, words]
  have := lo.isLt
  have := mid.isLt
  omega

theorem product_words (q hi lo : Word) :
    words (rv64_mulhu q lo + q * hi) (q * lo) = q.toNat * words hi lo % 2^128 := by
  have high : rv64_mulhu q lo = mulHigh q lo := BitVec.setWidth_ushiftRight_eq_extractLsb
  rw [words, words, high, BitVec.toNat_add, mulHigh_eq, BitVec.toNat_mul,
    BitVec.toNat_mul, Nat.mul_add, ← Nat.mul_assoc]
  omega

def borrow (lo y : Word) : Word := if lo.ult y then 1 else 0

theorem sub_words (hi lo x y : Word) :
    words (hi - x - borrow lo y) (lo - y) =
      (words hi lo + 2^128 - words x y) % 2^128 := by
  have := hi.isLt
  have := lo.isLt
  have := x.isLt
  have := y.isLt
  simp only [words, borrow, BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_sub]
  split
  · rw [show (1 : Word).toNat = 1 from rfl]; omega
  · rw [show (0 : Word).toNat = 0 from rfl]; omega

/-- The same four-instruction limb subtraction works before and after
the quotient correction. -/
theorem sub_exact {x y m : ℕ} (small : m < 2^128) (e : x = y + m)
    {hi lo a b : Word}
    (hx : words hi lo = x % 2^128) (hy : words a b = y % 2^128) :
    words (hi - a - borrow lo b) (lo - b) = m := by
  rw [sub_words, hx, hy]
  omega

theorem residual {l : ℕ} (hl : l < 4) (x : BitVec 144) :
    let q := (estimate l x).toNat
    let n := newNX l
    let z := x.toNat - q * n
    x.toNat = q * n + z ∧ z < 2^113 ∧
      z = (if q = x.toNat / n then 0 else n) + x.toNat % n := by
  obtain ⟨hn, _, _, size, _⟩ := widths l hl
  obtain ⟨lo, hi⟩ := estimate_bounds hl x
  have md := Nat.mod_lt x.toNat hn
  have e := Nat.mod_add_div' x.toNat (newNX l)
  dsimp only
  rcases (show x.toNat / newNX l = (estimate l x).toNat ∨
      x.toNat / newNX l = (estimate l x).toNat + 1 by omega) with h|h
  · rw [h] at e
    rw [if_pos h.symm]
    omega
  · rw [h, Nat.add_mul, one_mul] at e
    rw [if_neg (by omega)]
    omega

#print axioms low_words
#print axioms product_words
#print axioms sub_words
#print axioms sub_exact
#print axioms residual
end Alias29.U2752.DrawResidual
