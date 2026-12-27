import Alias29ContactsEnvelope

/-! Statement and proofs; built by the lead before landing.

Adapted from `Alias29ContactsEnvelope.dominates` (same proof); changes: only one slot `h0` is replaced by the fill weights,
every other slot keeps its own (nonnegative) weights, so a coupled slot can be bounded while the slot it depends on stays
arbitrary (for example a point mass).
Statement first. `dominates_slot`: for `h0 : H`, nonnegative weights `w h` and `Bounds x (w h0) a p`,
`moment x w d ≤ moment x (fun h => if h = h0 then fill x a p else w h) d`.
The hypotheses are jointly satisfiable (for example `fill x a p` itself at `h0`). -/

namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts Contacts.Masks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

variable {H : Type} [Fintype H] [DecidableEq H]

theorem dominates_slot (x : Site) (w : H → Site → ℚ) (h0 : H) (a p : ℚ)
    (hw : ∀ h s, 0 ≤ w h s) (b : Bounds x (w h0) a p) (d : ℕ) :
    moment x w d ≤ moment x (fun h => if h = h0 then fill x a p else w h) d := by
  apply Masks.replacement
  · intro _; norm_num [uniform]
  · intro h i; exact div_nonneg (hw h i.1) (Nat.cast_nonneg _)
  · intro h i
    by_cases hh : h = h0
    · subst hh
      simp only [draws, perColumn, if_true]
      exact div_nonneg (fillPositive b i.1) (Nat.cast_nonneg _)
    · simp only [draws, perColumn, if_neg hh]
      exact div_nonneg (hw h i.1) (Nat.cast_nonneg _)
  · intro h
    by_cases hh : h = h0
    · subst hh
      unfold draws
      simp only [if_true]
      rw [drawSum, drawSum, b.total, fillSum]
    · simp only [draws, if_neg hh]
  · intro h i t hit
    by_cases hh : h = h0
    · subst hh
      simp only [draws, perColumn, if_true]
      have supp : Support ((i.1.val : ℤ) - x.val) := touchSupport (affectsTouch hit)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      by_cases eq : i.1 = x
      · rw [eq, fillCenter]; exact b.center
      · rw [(fillFlat x a p).2 i.1 eq supp]
        exact b.other _ (loc eq supp)
    · simp only [draws, perColumn, if_neg hh]
      exact le_rfl

#print axioms dominates_slot
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
