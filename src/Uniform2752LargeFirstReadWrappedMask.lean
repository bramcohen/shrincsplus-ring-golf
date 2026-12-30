import Uniform2752LargeFirstReadWrappedCell
import Uniform2752InteriorBandPopcBits

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef
open scoped Classical
noncomputable section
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

#print axioms mask_cell
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
