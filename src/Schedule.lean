import Match_CodeWBase
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.ModEq
import Whole
import Mathlib.Data.Vector.Basic
import Mathlib.SetTheory.Cardinal.Finite
namespace ContactSchedule
abbrev Test := ℕ → ℕ → ℕ → List Bool → Prop
variable (P : Test) (t : ℕ → Bool) (z : ℕ → ℕ) (i x g : ℕ) (gs : List ℕ)
variable (route : ∀ j, z (j+1) = (2*z j+(t j).toNat)%2049)
include route
omit route
include route in
end ContactSchedule
namespace ContactSchedule
end ContactSchedule
