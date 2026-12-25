import FreshRetryRows

/-! Average retry mass at one fixed history, over a uniform digest and
a separate uniform visit sample. A reused suffix costs its entire mass. -/

namespace Uniform2752.FreshRetry
open Finset BigOperators ShrincsGolfCandidate.Match
set_option autoImplicit false

/-- With at most `j` previous failures, pay for the screened fresh visits
and allow each previous suffix its maximum digest weight. -/
def ceiling (j : ℕ) : ℚ :=
  1320465 / 10^11 * sumShare + j * (683 / 10^16)

theorem ceiling_zero : ceiling 0 ≤ 24106 / 10^15 := by decide +kernel

theorem ceiling_le {j : ℕ} (hj : j < 26) : ceiling j ≤ 25814 / 10^15 := by
  refine le_trans (b := ceiling 25) ?_ (by decide +kernel)
  unfold ceiling
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show j ≤ 25 by omega)) (by norm_num))

theorem ceiling_retry {j : ℕ} (hj : j < 26) : ceiling j ≤ 26 / 10^12 :=
  (ceiling_le hj).trans (by decide +kernel)

variable {Pl Ω : Type} (S : BitVec 256 → Option Pl) (used : Pl → Prop)
  (failed : BitVec 256 → Pl → Ω → Prop)

/-- A skipped digest cannot cause a retry. -/
def retry (x : BitVec 256 × Ω) : Prop :=
  ∃ s, S x.1 = some s ∧ failed x.1 s x.2

variable [Fintype Ω] [Nonempty Ω]

/-- On a fresh selection the stages need only cover failures. Their
address plans and the common visit sample's decompositions can depend on
the digest and place. No visit law is required at a reused suffix. -/
theorem average_le
    (fresh : ∀ a s, S a = some s → ¬used s →
      ∃ v : Visit Ω, ∀ ω, failed a s ω → v.fails ω) :
    pr (retry S failed) ≤ pr (fun a => ∃ s, S a = some s) * (sumShare : ℝ) +
      pr (fun a => ∃ s, S a = some s ∧ used s) := by
  classical
  have pos : (0 : ℝ) ≤ sumShare := Rat.cast_nonneg.mpr sumShare_bounds.1
  unfold pr
  rw [ex_prod, expect_mul, ← expect_add_distrib]
  refine ex_le_ex fun a => ?_
  change pr (fun ω => retry S failed (a, ω)) ≤ _
  by_cases h : ∃ s, S a = some s ∧ used s
  · rw [if_pos h]
    obtain ⟨s, e, _⟩ := h
    rw [if_pos (show ∃ s, S a = some s from ⟨s, e⟩), one_mul]
    exact le_add_of_nonneg_of_le pos (pr_le_one _)
  rw [if_neg h, add_zero]
  by_cases hs : ∃ s, S a = some s
  · rw [if_pos hs, one_mul]
    obtain ⟨s, e⟩ := hs
    obtain ⟨v, cover⟩ := fresh a s e (fun u => h ⟨s, e, u⟩)
    refine (pr_mono ?_).trans v.le
    rintro ω ⟨t, ht, f⟩
    have eq : t = s := Option.some.inj (ht.symm.trans e)
    subst t
    exact cover ω f
  · rw [if_neg hs, zero_mul]
    have none (ω : Ω) : ¬retry S failed (a, ω) := fun ⟨s, e, _⟩ => hs ⟨s, e⟩
    simp [pr, none]

/-- Inputs for the 197-copy selector. The two digest caps are separate
from the obligation to realize failures by fresh scans and shortages. -/
theorem retry_le {j : ℕ}
    (accepted : pr (fun a => ∃ s, S a = some s) ≤ ((1320465/10^11 : ℚ) : ℝ))
    (reuse : pr (fun a => ∃ s, S a = some s ∧ used s) ≤
      ((j * (683/10^16) : ℚ) : ℝ))
    (fresh : ∀ a s, S a = some s → ¬used s →
      ∃ v : Visit Ω, ∀ ω, failed a s ω → v.fails ω) :
    pr (retry S failed) ≤ (ceiling j : ℝ) := by
  refine (average_le S used failed fresh).trans ?_
  rw [ceiling, Rat.cast_add, Rat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right accepted
    (Rat.cast_nonneg.mpr sumShare_bounds.1)) reuse

#print axioms ceiling_zero
#print axioms ceiling_le
#print axioms ceiling_retry
#print axioms average_le
#print axioms retry_le

end Uniform2752.FreshRetry
