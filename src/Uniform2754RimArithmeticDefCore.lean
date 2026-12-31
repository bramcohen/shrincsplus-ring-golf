import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
abbrev Cut := ℕ × ℕ
abbrev Moments := Cut → ℕ → ℕ → ℤ
def Tiny (T : Moments) (m : ℤ) : Prop :=
 ∀ u, T u 0 0 = 0 ∧ T u 0 1 = 0 ∧ T u 1 0 = m
abbrev Sym := Bool × Bool × Bool
abbrev Pattern := List Sym
abbrev Word := List ℕ
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
