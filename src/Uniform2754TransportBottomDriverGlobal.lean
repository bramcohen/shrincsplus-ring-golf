import Uniform2754TransportBottomDriverRates
import Uniform2754TransportExterior
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

variable (m : Width) (pos : Place) (sk : Answer)
    (policy : EnvironmentData → Uniform2754.Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
    (f : Table → ℚ) (cap : ℚ)

def successes : Finset Table :=
  univ.filter (fun T => ∃ out, Success m pos sk policy T fuel out)

theorem global_bound (price : WalkRates m pos sk policy fuel again fs f cap) :
    (∑ U ∈ successes m pos sk policy fuel, f U) ≤
      cap * (successes m pos sk policy fuel).card :=
  exterior_bound (fun T => ∃ out, Success m pos sk policy T fuel out) f cap
    (fun T => positive_bound m pos sk policy T fuel again fs f cap
      (rates_of_walk m pos sk policy fuel again fs f cap price T))

#print axioms global_bound
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
