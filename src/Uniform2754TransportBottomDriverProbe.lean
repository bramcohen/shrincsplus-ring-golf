import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Uniform2754TransportJoint
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace Uniform2754.Menu.Transport.Probe
open Finset Fintype
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option exponentiation.threshold 550
variable {D : Type} [Fintype D] [DecidableEq D] (E : D → Finset Label)
 (small : ∀ i, (E i).card ≤ 24)
def ceiling : ℚ := m / (1 - 24*m)
abbrev Query (D : Type) := (D → Label) → D × Label
variable (q : Query D)
end
end Uniform2754.Menu.Transport.Probe
