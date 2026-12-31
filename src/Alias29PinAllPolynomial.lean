import Alias29PinAllGroup
import Mathlib.Algebra.Polynomial.Coeff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Polynomial
def shapeTerm (P : Prop) (n : ℕ) : Polynomial ℕ :=
 if n=0 ↔ P then monomial n (if n=0 then 1 else endCount n) else 0
def shapePoly (n : ℕ) := ∑ k ∈ range (n+1),shapeTerm False k
def polyPrice (n d : ℕ) := ((shapePoly n)^d).coeff n * n.factorial
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
