import Uniform2754CallsPrice
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 370000
section
variable {K V : Type} (D : K → Prop)
def refresh (h g : K → V) (k : K) := if D k then g k else h k
variable [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
end
variable (w : Width) (p : Place)
def newDraw (h g : Draw) := refresh (searchAt w p) h g
def Outside {A : Type} (f : Draw → A) : Prop :=
 ∀ h g, f (newDraw w p h g) = f h
end
end Uniform2754.Calls.Wire
