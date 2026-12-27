import Uniform2752QuietCover
import Uniform2752QuietCountMoment

/-! Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752QuietCountMoment.moment_sum_le_counts` (its `step1`, the fibre decomposition by site vector); changes: the
summand is an arbitrary nonnegative function `F` of the site vector, not a moment, and the tuples are a union of product sets.
Statement first. `fiber_sum`: `∑ x ∈ T, F (sitesOf p x) = ∑ e, (card of {x ∈ T | sitesOf p x = e}) * F e`.
`pi_count`: for a product set, `card {x ∈ piFinset S | sitesOf p x = e} = ∏ h, countSite p (S h) (e h)`.
`support_phi`: if every tuple of `T` lies in the product set of some `c ∈ C` and `F ≥ 0`, then
`∑ x ∈ T, F (sitesOf p x) ≤ ∑ c ∈ C, ∑ e, (∏ h, countSite p (S c h) (e h)) * F e`.
The hypotheses are jointly satisfiable (for example `T = ∅`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X]

theorem fiber_sum (p : X → Path) (T : Finset (H → X)) (F : (H → Site) → ℚ) :
    ∑ x ∈ T, F (sitesOf p x) =
      ∑ e, ((T.filter fun x => sitesOf p x = e).card : ℚ) * F e := by
  rw [← sum_fiberwise (s := T) (g := sitesOf p)]
  apply sum_congr rfl
  intro e _
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem pi_count (p : X → Path) (S : H → Finset X) (e : H → Site) :
    (((Fintype.piFinset S).filter fun x => sitesOf p x = e).card : ℚ) =
      ∏ h, (countSite p (S h) (e h) : ℚ) := by
  have hset : (Fintype.piFinset S).filter (fun x => sitesOf p x = e) =
      Fintype.piFinset (fun h => (S h).filter fun y => (p y).site 44 = e h) := by
    ext x
    simp only [mem_filter, Fintype.mem_piFinset, sitesOf, funext_iff]
    constructor
    · rintro ⟨h1, h2⟩ h
      exact ⟨h1 h, h2 h⟩
    · intro h
      exact ⟨fun j => (h j).1, fun j => (h j).2⟩
  rw [hset, Fintype.card_piFinset]
  push_cast
  rfl

theorem support_phi (p : X → Path) {ι : Type} (T : Finset (H → X)) (C : Finset ι)
    (S : ι → H → Finset X) (F : (H → Site) → ℚ) (hF : ∀ e, 0 ≤ F e)
    (hT : ∀ x ∈ T, ∃ c ∈ C, x ∈ Fintype.piFinset (S c)) :
    ∑ x ∈ T, F (sitesOf p x) ≤ ∑ c ∈ C, ∑ e, (∏ h, (countSite p (S c h) (e h) : ℚ)) * F e := by
  have hnn : ∀ x : H → X, 0 ≤ F (sitesOf p x) := fun x => hF _
  refine (Uniform2754.ChainDetailed.Product.cover_sum_le T C (fun c => Fintype.piFinset (S c))
    (fun x => F (sitesOf p x)) hnn hT).trans (le_of_eq ?_)
  refine sum_congr rfl fun c _ => ?_
  rw [fiber_sum]
  exact sum_congr rfl fun e _ => by rw [pi_count]

#print axioms fiber_sum
#print axioms pi_count
#print axioms support_phi
end
end Short2755.Primary.RootGame.Alias29.Reentry
