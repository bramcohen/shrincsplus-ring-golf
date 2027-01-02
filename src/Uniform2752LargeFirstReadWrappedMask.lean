import Uniform2752InteriorBandBlockCell
import Uniform2752InteriorBandPopcBits
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef
open scoped Classical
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
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

theorem mask_of_member (h : ℕ) (ivs : List (ℕ × ℕ)) (start i : ℕ)
    (hit : start.testBit i = true ∨ ∃ iv ∈ ivs, (block iv.1 iv.2 h).testBit i = true) :
    (imageMask h ivs start).testBit i = true := by
  induction ivs generalizing start with
  | nil =>
    exact hit.resolve_right (by simp)
  | cons a l ih =>
    apply ih (start ||| block a.1 a.2 h)
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases hit with b|⟨iv,mem,b⟩
    · exact Or.inl (Or.inl b)
    rcases List.mem_cons.mp mem with rfl|mem
    · exact Or.inl (Or.inr b)
    exact Or.inr ⟨iv,mem,b⟩

theorem mask_cell {h z t : ℕ} {ivs : List (ℕ × ℕ)} (ht : t < 2^h)
    (cell : ∃ iv ∈ ivs, iv.1 ≤ z/4 ∧ z/4 < iv.2) :
    (imageMask h ivs 0).testBit ((2^h*z+t)%2049) = true := by
  obtain ⟨iv,mem,lo,hi⟩ := cell
  exact mask_of_member _ _ _ _ (Or.inr ⟨iv,mem,bit_of_cell lo hi ht⟩)
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
