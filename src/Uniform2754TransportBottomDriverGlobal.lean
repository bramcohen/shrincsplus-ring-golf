import Uniform2754TransportBottomDriverLaw
import Uniform2754TransportTapeSlots
import Uniform2754TransportQueueSiteCombined
import Uniform2754TransportEnvironment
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
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
