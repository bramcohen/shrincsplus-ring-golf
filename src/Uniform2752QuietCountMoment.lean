import Uniform2752QuietMoment

/-! Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752QuietMoment.moment_sum_le` (and `Alias29ContactsGuardLaw.countProjection`); changes: the tuples need not
form a product set; it is enough that the number of tuples with a given site vector is at most the product of the per-slot
site masses. This is the form needed when a slot's set depends on another slot (the coupled pair: the second member's set
depends on the first member's prefix).
Statement first. `moment_sum_le_counts`: for a finite set `T` of tuples `x : H → X`, masses `M j ≥ 0`, site weights `W j`
with `Bounds site (W j) (a j) (q j)`, and
`hT : ∀ e : H → Site, (card of {x ∈ T | sitesOf p x = e}) ≤ ∏ j, M j * W j (e j)`:
`∑ x ∈ T, momentAt site (sitesOf p x) (if sq then 2 else 1) ≤ (∏ j, M j) * (if sq then packedPair a q else packedOne a q)`.
The hypotheses are jointly satisfiable (for example `T = ∅`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
noncomputable section

variable {H X : Type} [Fintype H] [DecidableEq H]

set_option maxRecDepth 4000 in
theorem moment_sum_le_counts (p : X → Path) (T : Finset (H → X)) (M : H → ℚ) (W : H → Site → ℚ)
    (site : Site) (a q : H → ℚ) (hM : ∀ j, 0 ≤ M j)
    (hb : ∀ j, Bounds site (W j) (a j) (q j))
    (hT : ∀ e : H → Site,
      ((T.filter fun x => sitesOf p x = e).card : ℚ) ≤ ∏ j, M j * W j (e j)) (sq : Bool) :
    (∑ x ∈ T, momentAt site (sitesOf p x) (if sq then 2 else 1)) ≤
      (∏ j, M j) * (if sq then packedPair a q else packedOne a q) := by
  have hp := physicalPacked site W a q hb
  have hmom : PhysicalRanks.moment site W (if sq then 2 else 1) ≤
      (if sq then packedPair a q else packedOne a q) := by
    cases sq
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hp.1
    · simp only [↓reduceIte]
      exact hp.2
  have step1 : ∑ x ∈ T, momentAt site (sitesOf p x) (if sq then 2 else 1) =
      ∑ e, ((T.filter fun x => sitesOf p x = e).card : ℚ) * momentAt site e (if sq then 2 else 1) := by
    rw [← sum_fiberwise (s := T) (g := sitesOf p)]
    apply sum_congr rfl
    intro e _
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [step1]
  calc ∑ e, ((T.filter fun x => sitesOf p x = e).card : ℚ) * momentAt site e (if sq then 2 else 1)
      ≤ ∑ e, ((∏ j, M j) * ∏ j, W j (e j)) * momentAt site e (if sq then 2 else 1) := by
        refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_right ?_ (momentPositive ..)
        have h := hT e
        rwa [prod_mul_distrib] at h
    _ = (∏ j, M j) * PhysicalRanks.moment site W (if sq then 2 else 1) := by
        rw [momentEq, mul_sum]
        exact sum_congr rfl fun e _ => by ring
    _ ≤ (∏ j, M j) * (if sq then packedPair a q else packedOne a q) :=
        mul_le_mul_of_nonneg_left hmom (prod_nonneg fun j _ => hM j)

#print axioms moment_sum_le_counts
end
end Short2755.Primary.RootGame.Alias29.Reentry
