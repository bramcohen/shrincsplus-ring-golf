import Alias29ContactsGuardLaw

/-! Statement and proofs; built by the lead before landing.

Adapted from `Alias29ContactsGuardLaw.boundedMoment` (same proof); changes: the helper sets are no longer `History` sets with the
`terminalLaw` bounds, they carry any `Bounds` of their time-44 site distribution, so quiet and fixed-pin helpers (`quiet_bounds`,
`pin_bounds`) enter on the same footing as histories (docs/reduction/Uniform2754WorkerThreeQuiet.md §3, "the comparison therefore
iterates over the helpers").
Statement first. `count_le_mass`: if `S.card ≤ M` then `countSite p S r ≤ M * distribution p S M c r` for every `r`.
`moment_sum_le`: for helper sets `S j` with masses `M j ≥ (S j).card` and
`hb : ∀ j, Bounds site (distribution p (S j) (M j) site) (a j) (q j)`, for `sq : Bool`:
`∑ e ∈ Fintype.piFinset S, momentAt site (sitesOf p e) (if sq then 2 else 1) ≤
  (∏ j, M j) * (if sq then packedPair a q else packedOne a q)`.
The hypotheses are jointly satisfiable (for example all `S j = ∅`, `M j = 0`... or any family of single helpers with `Bounds` from
`quiet_bounds`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
noncomputable section

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X]

theorem count_le_mass (p : X → Path) (S : Finset X) (M : ℚ) (c r : Site)
    (hM : (S.card : ℚ) ≤ M) : (countSite p S r : ℚ) ≤ M * distribution p S M c r := by
  have nz : 0 ≤ M := (Nat.cast_nonneg S.card).trans hM
  have f : (S.card : ℚ) / M ≤ 1 := div_le_one_of_le₀ hM nz
  have pos (r : Site) : 0 ≤ (if r = c + 1 then 1 - S.card / M else 0) := by
    split <;> linarith
  have cc : (countSite p S r : ℚ) ≤ S.card := by
    exact_mod_cast card_filter_le S (fun x => (p x).site 44 = r)
  rw [distribution, mul_add]
  by_cases a : M = 0
  · rw [a, zero_mul, zero_mul, add_zero]
    exact cc.trans (hM.trans a.le)
  rw [mul_div_cancel₀ _ a]
  exact le_add_of_nonneg_right (mul_nonneg nz (pos _))

set_option maxRecDepth 4000 in
theorem moment_sum_le (p : X → Path) (S : H → Finset X) (M : H → ℚ) (site : Site) (a q : H → ℚ)
    (hM : ∀ j, ((S j).card : ℚ) ≤ M j)
    (hb : ∀ j, Bounds site (distribution p (S j) (M j) site) (a j) (q j)) (sq : Bool) :
    (∑ e ∈ Fintype.piFinset S, momentAt site (sitesOf p e) (if sq then 2 else 1)) ≤
      (∏ j, M j) * (if sq then packedPair a q else packedOne a q) := by
  let W := fun j => distribution p (S j) (M j) site
  have hp := physicalPacked site W a q hb
  have b : PhysicalRanks.moment site W (if sq then 2 else 1) ≤
      (if sq then packedPair a q else packedOne a q) := by
    cases sq
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hp.1
    · simp only [↓reduceIte]
      exact hp.2
  have nz (j) := (Nat.cast_nonneg _).trans (hM j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (prod_nonneg fun j _ => nz j))
  rw [countProjection p S (fun e => momentAt site e (if sq then 2 else 1)),
    momentEq, mul_sum]
  apply sum_le_sum
  intro e _
  rw [← mul_assoc, ← prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => by positivity)
    (fun j _ => count_le_mass p (S j) (M j) site (e j) (hM j))) (momentPositive ..)

#print axioms count_le_mass
#print axioms moment_sum_le
end
end Short2755.Primary.RootGame.Alias29.Reentry
