import Uniform2752LargeCut

/-!
# The weighted spill over the 51 rows of First (part (b))

First §8 (`docs/reduction/Uniform2754WorkerThreeEarlyFirst.md`) pays the count-limit spill
once per row:

    S(u,q) = C(q,34)/u^34 + C(q,19)/(16u)^19 + 10·C(q,13)/B^13 + 11·C(q,15)/1024^15,

with `B = 2048` and `u = 16·2^k`. Large §1 weights each row `(k, q)`, `29 ≤ q ≤ 45`, by
`W(k,q) = 2^20 · 10^6 · weightW k q` ticks (`weightW` of Uniform2752LargeCut). So the spill's
total share of the First row of Large's table, in ticks of `2^-20 µG`, is

    Σ_{k < 3} Σ_{29 ≤ q ≤ 45} 2^20 · 10^6 · weightW k q · S(16·2^k, q) ≤ 303597.

* `spillS`: the closed form `S(u,q)`.
* `spill_rows`: the bound above, by `decide +kernel` (exact rationals). It is 303596.06...,
  out of the First row's 390,492,639 ticks.
* `spill_live`: the same sum in the `live k i ∧ i + 1 < 46` indexing of `large_rows`.

`spillS` is the probability bound that `Uniform2752SpillTail.spill` gives at
`m = 34, 19, 13, 15`, `n₃ = 10`, `n₄ = 11` and marginals `1/u, 1/(16u), 1/B, 1/1024`. Those
marginals are First §8's named interval bounds and are not proved here. Named hypotheses: none;
the statements are closed literals.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
open scoped Classical

/-- First §8's spill `S(u,q)`. -/
def spillS (u q : ℕ) : ℚ :=
  (q.choose 34 : ℚ) / (u:ℚ)^34 + (q.choose 19 : ℚ) / (16 * (u:ℚ))^19 +
    10 * ((q.choose 13 : ℚ) / 2048^13) + 11 * ((q.choose 15 : ℚ) / 1024^15)

theorem spill_rows :
    ∑ k : Fin 3, ∑ q ∈ Icc 29 45, 2^20 * 10^6 * weightW k q * spillS (16 * 2^k.val) q ≤ 303597 := by
  unfold weightW
  decide +kernel

theorem spill_live :
    ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) * spillS (16 * 2^k.val) (i+1) else 0) ≤ 303597 := by
  refine le_of_eq_of_le ?_ spill_rows
  apply sum_congr rfl
  intro k _
  rw [← sum_filter]
  have e : (range 98).filter (fun i => live k i ∧ i + 1 < 46) = Icc 28 44 := by
    ext i
    simp only [mem_Icc, live, edgeCut]
    fin_cases k <;> simp <;> omega
  have im : Icc 29 45 = (Icc 28 44).image (· + 1) := by decide
  rw [e, im, sum_image]
  intro a _ b _ h
  simp only at h
  omega

end Short2755.Primary.RootGame.Alias29.Reentry
