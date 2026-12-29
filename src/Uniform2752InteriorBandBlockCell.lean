import Uniform2752InteriorBandBlockBit

/-! Decode a set bit as one subcell of a depth-nine cell in
the uncovered interval. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Uniform2752InteriorBandSieveShortRef
set_option autoImplicit false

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

#print axioms block_cell
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
