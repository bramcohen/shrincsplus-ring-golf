import Top2752KeygenTieFull

/-! The shared-budget keygen tie required by the completeness assembly. -/
namespace Alias29.U2752.KeygenTie
open ShrincsGolf
set_option autoImplicit false

theorem keygen_tie_and_budget :
    ∃ b : Keygen.Budget, b.bound < CYCLE_LIMIT ∧
      ∀ sk, ∃ T : Tie sk, budgetOf T = b ∧
        T.mL + (T.mP + (T.mK + T.mR)) ≤ 130 * (T.BL + T.BP + T.BR) +
          (T.XL + T.XP + T.XR + T.XK) := by
  exact ⟨budgetOf (tie 0), tie_fits 0, fun sk => ⟨tie sk, rfl, tie_hm sk⟩⟩

#print axioms keygen_tie_and_budget
end Alias29.U2752.KeygenTie
