import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
open Finset
noncomputable section
set_option maxHeartbeats 1800000
def factor (b c i j : ℕ) := b.descFactorial i * c.descFactorial j
structure Entry where
 b : ℕ
 c : ℕ
 w : ℚ
def grid (s : Finset Entry) (i j : ℕ) :=
 ∑ a ∈ s, a.w * factor a.b a.c i j
variable {s : Finset Entry} {h : ℕ}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
