import Uniform2752LevelsPlan

/-! Statement and proofs; built by the lead before landing.

`Cert.price` (Uniform2752TreePrice) asks `hu : u ≤ 1024` for the last index of the certificate; the
plan `Levels.Plan` hands its field `groups` there (`Plan.cert : Cert i shape n scarcity groups`).

* `groupCount_le`: `Trees.groupCount i ≤ 1024` (`511, 991, 511`), by `decide` on `Fin 3`.
* `plan_groups_le`: `(plan lw hlw i).groups ≤ 1024` for all `lw hlw i` (via `plan_counts`).
No big literal is decided. -/

namespace Uniform2752.PlanGroups
set_option autoImplicit false

theorem groupCount_le : ∀ i : Fin 3, Uniform2752.Trees.groupCount i ≤ 1024 := by
  decide

theorem plan_groups_le (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) (i : Fin 3) :
    (Uniform2752.LevelsPlan.plan lw hlw i).groups ≤ 1024 := by
  rw [(Uniform2752.LevelsPlan.plan_counts lw hlw i).2]
  exact groupCount_le i

#print axioms Uniform2752.PlanGroups.groupCount_le
#print axioms Uniform2752.PlanGroups.plan_groups_le

end Uniform2752.PlanGroups
