import Uniform2752QuietPair

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): a nonnegative sum over a set of tuples covered by finitely many product sets.
Statement first. `cover_sum_le`: for a finite set `T` of tuples `a : Fin q → X`, a finite index set `C`, product factors
`S c : Fin q → Finset X`, a nonnegative `f`, and `∀ a ∈ T, ∃ c ∈ C, a ∈ Fintype.piFinset (S c)`:
`∑ a ∈ T, f a ≤ ∑ c ∈ C, ∑ a ∈ Fintype.piFinset (S c), f a`.
It reduces the sum over `witnessSupport` (a union over depth-4 prefix choices of product sets) to a sum of product sums, each
bounded by `moment_sum_le` and `fee_sum_le`.
The hypotheses are jointly satisfiable (for example `T = ∅`, or `C = {c}` with `T = piFinset (S c)`). -/

namespace Uniform2754.ChainDetailed.Product
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
noncomputable section

theorem cover_sum_le {q : ℕ} {X ι : Type} [DecidableEq X] (T : Finset (Fin q → X)) (C : Finset ι)
    (S : ι → Fin q → Finset X) (f : (Fin q → X) → ℚ) (hf : ∀ a, 0 ≤ f a)
    (hT : ∀ a ∈ T, ∃ c ∈ C, a ∈ Fintype.piFinset (S c)) :
    ∑ a ∈ T, f a ≤ ∑ c ∈ C, ∑ a ∈ Fintype.piFinset (S c), f a := by
  calc ∑ a ∈ T, f a ≤ ∑ a ∈ T, ∑ c ∈ C, (if a ∈ Fintype.piFinset (S c) then f a else 0) := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨c, hc, hac⟩ := hT a ha
        have h1 : f a = (if a ∈ Fintype.piFinset (S c) then f a else 0) := (if_pos hac).symm
        rw [h1]
        exact single_le_sum (f := fun c => if a ∈ Fintype.piFinset (S c) then f a else 0)
          (fun c _ => by split_ifs <;> simp [hf a]) hc
    _ = ∑ c ∈ C, ∑ a ∈ T, (if a ∈ Fintype.piFinset (S c) then f a else 0) := sum_comm
    _ ≤ ∑ c ∈ C, ∑ a ∈ Fintype.piFinset (S c), f a := by
        refine sum_le_sum fun c _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
          (fun a _ _ => hf a)

#print axioms cover_sum_le
end
end Uniform2754.ChainDetailed.Product
