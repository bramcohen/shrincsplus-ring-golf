import Uniform2752QuietPair

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): a nonnegative sum over a set of tuples covered by finitely many product sets.
Statement first. `cover_sum_le`: for a finite set `T` in a type `Y` with decidable equality (later `Y = Fin q → X`), a finite index
set `C`, finite sets `P c`, a nonnegative `f`, and `∀ a ∈ T, ∃ c ∈ C, a ∈ P c`: `∑ a ∈ T, f a ≤ ∑ c ∈ C, ∑ a ∈ P c, f a`.
With `P c = Fintype.piFinset (S c)` it reduces the sum over `witnessSupport` (a union over depth-4 prefix choices of product sets)
to a sum of product sums, each bounded by `moment_sum_le` and `fee_sum_le`.
The hypotheses are jointly satisfiable (for example `T = ∅`, or `C = {c}` with `T = P c`). -/

namespace Uniform2754.ChainDetailed.Product
open Finset
open scoped BigOperators
set_option autoImplicit false
noncomputable section

theorem cover_sum_le {Y ι : Type} [DecidableEq Y] (T : Finset Y) (C : Finset ι)
    (P : ι → Finset Y) (f : Y → ℚ) (hf : ∀ a, 0 ≤ f a)
    (hT : ∀ a ∈ T, ∃ c ∈ C, a ∈ P c) :
    ∑ a ∈ T, f a ≤ ∑ c ∈ C, ∑ a ∈ P c, f a := by
  calc ∑ a ∈ T, f a ≤ ∑ a ∈ T, ∑ c ∈ C, (if a ∈ P c then f a else 0) := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨c, hc, hac⟩ := hT a ha
        have h1 : f a = (fun c => if a ∈ P c then f a else 0) c := by simp [hac]
        have h2 : (fun c => if a ∈ P c then f a else 0) c ≤
            ∑ c ∈ C, (if a ∈ P c then f a else 0) :=
          single_le_sum (f := fun c => if a ∈ P c then f a else 0)
            (fun c _ => by split_ifs <;> simp [hf a]) hc
        exact h1.le.trans h2
    _ = ∑ c ∈ C, ∑ a ∈ T, (if a ∈ P c then f a else 0) := sum_comm
    _ ≤ ∑ c ∈ C, ∑ a ∈ P c, f a := by
        refine sum_le_sum fun c _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
          (fun a _ _ => hf a)

#print axioms cover_sum_le
end
end Uniform2754.ChainDetailed.Product
