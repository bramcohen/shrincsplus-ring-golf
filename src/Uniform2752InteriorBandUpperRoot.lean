import Uniform2752InteriorBandPrice
import Mathlib

/-! The tariff needs only an upper root. Every bisection step
preserves the upper inequality, regardless of the fuel. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
open Uniform2752InteriorBandValue Uniform2752InteriorBandPrice
set_option autoImplicit false

theorem ceil_mul (n d : ℕ) (pos : 0 < d) : n ≤ cdiv n d * d := by
  have h := Nat.mod_lt (n+d-1) pos
  have e := Nat.mod_add_div (n+d-1) d
  unfold cdiv
  rw [Nat.mul_comm d _] at e
  omega

theorem bit_cap (n : ℕ) : n < 2^bitLength n := by
  unfold bitLength
  split
  · subst n
    norm_num
  exact Nat.lt_log2_self

theorem upper_aux (n k fuel lo hi : ℕ) (h : n ≤ hi^k) :
    n ≤ (rootAux n k fuel lo hi)^k := by
  induction fuel generalizing lo hi with
  | zero => exact h
  | succ fuel ih =>
    rw [rootAux]
    split
    · dsimp only
      split
      · exact ih _ _ ‹_›
      exact ih _ _ h
    exact h

theorem upper_root (n k : ℕ) (pos : 0 < k) : n ≤ (root n k)^k := by
  apply upper_aux
  rw [← pow_mul]
  exact (bit_cap n).le.trans (Nat.pow_le_pow_right (by decide) (ceil_mul _ _ pos))

theorem max_mem (xs : List ℕ) {x : ℕ} (mem : x ∈ xs) : x ≤ maxList xs := by
  have h (ys : List ℕ) (a : ℕ) : a ≤ ys.foldl max a ∧
      ∀ b ∈ ys, b ≤ ys.foldl max a := by
    induction ys generalizing a with
    | nil => simp
    | cons t ys ih =>
      obtain ⟨lo,rest⟩ := ih (max a t)
      rw [List.foldl_cons]
      refine ⟨by omega,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|m
      · omega
      exact rest _ m
  exact (h xs 0).2 _ mem

#print axioms upper_root
#print axioms max_mem
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
