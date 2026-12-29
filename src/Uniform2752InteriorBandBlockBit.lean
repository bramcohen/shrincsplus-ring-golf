import Uniform2752InteriorBandSieveShortRef
import Mathlib

/-! Every set bit of a wrapped interval has a representative
in the underlying interval, including the full-mask case. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Uniform2752InteriorBandSieveShortRef
set_option autoImplicit false

theorem low_bits (n i : ℕ) : (2^n - 1 : ℕ).testBit i = true ↔ i < n := by
  have e := Nat.testBit_two_pow_sub_succ (x := 0) (Nat.two_pow_pos n) i
  change (2^n - (0+1) : ℕ).testBit i = true ↔ i < n
  rw [e]
  simp

theorem wrapped_bit (r a n i : ℕ) (hr : 0 < r)
    (bit : (if r ≤ n then 2^r - 1 else
      let z := (2^n - 1) * 2^(a%r)
      (z &&& (2^r - 1)) ||| (z >>> r) : ℕ).testBit i = true) :
    ∃ j < n, (a+j)%r = i := by
  have mod := Nat.mod_lt a hr
  have step (j : ℕ) : (a+j)%r = (a%r+j)%r := (Nat.mod_add_mod a r j).symm
  have left (lt : i < r) (lo : a%r ≤ i) (hi : i < a%r+n) : ∃ j < n, (a+j)%r = i :=
    ⟨i-a%r,by omega,by rw [step,Nat.add_sub_of_le lo,Nat.mod_eq_of_lt lt]⟩
  have right (lt : i < r) (hi : r+i < a%r+n) : ∃ j < n, (a+j)%r = i :=
    ⟨r+i-a%r,by omega,by rw [step,Nat.add_sub_of_le (by omega),Nat.add_mod_left,Nat.mod_eq_of_lt lt]⟩
  split at bit
  · have lt := (low_bits _ _).mp bit
    by_cases lo : a%r ≤ i
    · exact left lt lo (by omega)
    exact right lt (by omega)
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_mul_two_pow,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,low_bits] at bit
  rcases bit with ⟨⟨lo,hi⟩,lt⟩|⟨lo,hi⟩
  · exact left lt lo (by omega)
  exact right (by omega) (by omega)

#print axioms wrapped_bit
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
