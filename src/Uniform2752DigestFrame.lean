import Uniform2752DigestRates

/-! Local skip bound on a fresh answer together with an arbitrary
finite repaint. Selection happens before visiting a place, so changing
the repaint cannot turn a selected visit into a skip. -/
namespace Uniform2752.Digest
open ShrincsGolf Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2752.Loop (Job History nonce step)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open ShrincsGolfCandidate.Match Finset
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] msg

variable (mark : Mark) (fs : History Place) {Ω H Out : Type} [Fintype Ω] [Nonempty Ω]

/-- A selected visit must issue or retry. Its outcome and the new
history may depend on the entire fresh pair. -/
theorem skip_le (frame : BitVec 256 × Ω → Decision H)
    (runs : ∀ a s, select mark fs a = some s → ∀ w, skipped (frame (a,w)) = 0) :
    (𝔼 o, (skipped (frame o) : ℝ)) ≤ ((1 - floor fs.length : ℚ) : ℝ) := by
  rw [Rat.cast_sub, Rat.cast_one, le_sub_iff_add_le]
  refine le_trans (add_le_add le_rfl (non_skip mark fs)) ?_
  rw [ex_prod, pr, ← expect_add_distrib]
  apply ex_le_const
  intro a
  split
  · rename_i picked
    obtain ⟨s,hs⟩ := picked
    simp [runs a s hs]
  · rw [add_zero]
    apply ex_le_const
    intro w
    cases frame (a,w) <;> simp [skipped]

/-- Specialize to the public loop. The seed and the table can both
vary with the fresh pair. The current message answer must be its first
component. This local statement works at any fuel, including 2²⁵. -/
theorem step_le (J : Job Place Out) (same : J.select fs = select mark fs)
    (m : Message) (top n : ℕ) (base : BitVec 256 × Ω → Salt)
    (table : BitVec 256 × Ω → Hash)
    (current : ∀ o, table o (msg (nonce (base o) top n) m) = o.1)
    (hj : fs.length < 26) :
    (𝔼 o, (skipped (step J m (base o) top (table o) n fs) : ℝ)) ≤
      ((1 - 1/81920 : ℚ) : ℝ) := by
  refine le_trans (skip_le mark fs _ ?_) (Rat.cast_le.mpr (skip_cap hj))
  intro a s hs w
  simp only [step, current, same, hs]
  split <;> rfl

#print axioms skip_le
#print axioms step_le
end
end Uniform2752.Digest
