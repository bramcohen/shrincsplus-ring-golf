import Uniform2752InteriorBandSieveShortRef
import Mathlib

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

theorem block_cell {l u h i : ℕ} (bit : (block l u h).testBit i = true) :
    ∃ z t : ℕ, l ≤ z/4 ∧ z/4 < u ∧ t < 2^h ∧ (2^h*z+t)%2049 = i := by
  unfold block mask at bit
  have hr : 0 < RES := by decide
  change ∃ z t : ℕ, l ≤ z/4 ∧ z/4 < u ∧ t < 2^h ∧ (2^h*z+t)%RES = i
  generalize RES = r at hr bit ⊢
  dsimp only at bit
  obtain ⟨j,hj,e⟩ := wrapped_bit r (l * 2^(h+2)) ((u-l) * 2^(h+2)) i hr bit
  have hl : l ≤ u := by
    by_contra! lt
    rw [Nat.sub_eq_zero_of_le lt.le,zero_mul] at hj
    omega
  let x := l * 2^(h+2) + j
  have top : x < u * 2^(h+2) := by
    rw [Nat.sub_mul] at hj
    unfold x
    omega
  have bot : l * 2^(h+2) ≤ x := Nat.le_add_right _ _
  have step : 2^(h+2) = 2^h*4 := by rw [pow_add]; rfl
  rw [step] at top bot
  refine ⟨x/2^h,x%2^h,?_,?_,Nat.mod_lt _ (Nat.two_pow_pos _),?_⟩
  · rw [Nat.div_div_eq_div_mul]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr bot
  · rw [Nat.div_div_eq_div_mul]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr top
  rw [Nat.div_add_mod]
  exact e

end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
