import Uniform2752InteriorBandBlockCell

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

theorem bit_of_wrap (r a n j : ℕ) (hr : 0 < r) (hj : j < n) :
    (if r ≤ n then 2^r - 1 else
      let z := (2^n - 1) * 2^(a%r)
      (z &&& (2^r - 1)) ||| (z >>> r) : ℕ).testBit ((a+j)%r) = true := by
  have hi := Nat.mod_lt (a+j) hr
  split
  · exact (low_bits _ _).mpr hi
  rename_i small
  have ha := Nat.mod_lt a hr
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_mul_two_pow,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,low_bits]
  rw [← Nat.mod_add_mod a r j]
  by_cases left : a%r+j < r
  · rw [Nat.mod_eq_of_lt left]
    exact Or.inl ⟨⟨by omega,by omega⟩,left⟩
  rw [Nat.mod_eq_sub_mod (by omega : r ≤ a%r+j), Nat.mod_eq_of_lt (by omega : a%r+j-r < r)]
  exact Or.inr ⟨by omega,by omega⟩

theorem bit_of_cell {l u h z t : ℕ} (low : l ≤ z/4) (high : z/4 < u)
    (ht : t < 2^h) : (block l u h).testBit ((2^h*z+t)%2049) = true := by
  let a := l*2^(h+2)
  let x := 2^h*z+t
  have bot : a ≤ x := by
    calc
      a = 2^h*(4*l) := by unfold a; ring
      _ ≤ 2^h*z := Nat.mul_le_mul_left _ (by omega)
      _ ≤ x := Nat.le_add_right ..
  have top : x < u*2^(h+2) := by
    calc
      x < 2^h*(z+1) := by unfold x; rw [Nat.mul_succ]; omega
      _ ≤ 2^h*(4*u) := Nat.mul_le_mul_left _ (by omega)
      _ = u*2^(h+2) := by ring
  have len : x-a < (u-l)*2^(h+2) := by rw [Nat.sub_mul]; unfold a at *; omega
  have hit := bit_of_wrap RES a _ (x-a) (by decide) len
  rw [Nat.add_sub_of_le bot] at hit
  exact hit

#print axioms bit_of_cell
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
