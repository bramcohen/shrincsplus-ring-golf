import Mathlib

/-! The masks in the tariff enumerate subsets of the site indices
without repetition. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
open Finset
set_option autoImplicit false

def mask (n a : ℕ) := (range n).filter (fun i => a.testBit i)

theorem unique_mask (n : ℕ) : Set.InjOn (mask n) ↑(range (2^n)) := by
  intro a ha b hb eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have h : i ∈ mask n a ↔ i ∈ mask n b := by rw [eq]
    simpa [mask,hi] using h
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow ((mem_range.mp ha).trans_le le),
      Nat.testBit_lt_two_pow ((mem_range.mp hb).trans_le le)]

theorem all_masks (n : ℕ) : (range (2^n)).image (mask n) = (range n).powerset := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun a _ =>
    mem_powerset.mpr (filter_subset _ _)) ?_
  rw [card_image_of_injOn (unique_mask n),card_range,card_powerset,card_range]

#print axioms all_masks
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
