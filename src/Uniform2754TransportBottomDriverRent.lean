import Uniform2754TransportBottomDriverAction
namespace Uniform2754.Menu.Transport.Probe
open Finset Fintype
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option exponentiation.threshold 550
variable {D : Type} [Fintype D] [DecidableEq D] (E : D → Finset Label)
 (small : ∀ i, (E i).card ≤ 24)
variable (q : Query D) (active : (D → Label) → Prop) [DecidablePred active]
def rent (x : D → Label) : ℚ := if active x then ceiling else 0
include small in
end
end Uniform2754.Menu.Transport.Probe
