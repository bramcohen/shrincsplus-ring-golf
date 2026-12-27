import Uniform2752WalkGuardFit
import Uniform2752WalkGuardRowEnough
import Uniform2752WalkGuardAgeBounds
import Uniform2752WalkGuardReindex

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3 of the note Uniform2754WorkerThreeWalkGuard: the guards of step `j` hold when the mass
is below `2^192` and the cube obeys inequality (2). Every row passes the age guard
(`fit_of_mass`) and, for `l ≤ 9`, the fee guard (`row_enough`), so `Setup.test` is true
(`test_of_mass`); in particular every valid row with `l ≤ 9` passes `enough` (`enough_of_mass`). -/
namespace WarmCore.Intake.Light
open Finset Token

theorem enough_of_mass (s : Setup) (j : Nat) (hq : s.q ≤ 28) (hu : s.u = 16 ∨ s.u = 32 ∨ s.u = 64)
    (hm : mass s j < 2 ^ 192) (hcube : ∀ k, k ≤ 28 → CubeAt (s.stage j) k) :
    ∀ o ∈ rowsAt s.q, o.1 ≤ 9 →
      Flow.enough (Flow.sample (s.state j) s.q (Setup.age s.u j).1 (Setup.age s.u j).2)
        (bounds (s.stage j)) o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2 = true := by
  intro o ho h9
  obtain ⟨ha, ha2, hb⟩ := age_bounds s.u j hu
  simp only [rowsAt, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ho
  exact row_enough s j _ _ (s.stage j) hq ha ha2 hb hm hcube o.1 o.2.1 o.2.2.1 o.2.2.2.1
    o.2.2.2.2 h9 (by omega) (by omega) (by omega)

theorem test_of_mass (s : Setup) (j : Nat) (hq : s.q ≤ 28) (hu : s.u = 16 ∨ s.u = 32 ∨ s.u = 64)
    (hm : mass s j < 2 ^ 192) (hcube : ∀ k, k ≤ 28 → CubeAt (s.stage j) k) :
    s.test j = true := by
  obtain ⟨ha, ha2, hb⟩ := age_bounds s.u j hu
  unfold Setup.test guards
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  intro l hl i hi g hg F hF G hG
  refine ⟨fit_of_mass s j l i g F G _ _ hq (by omega) (by omega) (by omega) ha ha2 hb hm, ?_⟩
  by_cases h9 : 9 < l
  · exact Or.inl h9
  · exact Or.inr (row_enough s j _ _ (s.stage j) hq ha ha2 hb hm hcube l i g F G (by omega)
      (by omega) (by omega) (by omega))

#print axioms enough_of_mass
#print axioms test_of_mass
end WarmCore.Intake.Light
