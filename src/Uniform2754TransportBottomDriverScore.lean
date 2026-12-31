import Uniform2754TransportBottomDriverProbe
import Uniform2754TransportBottomDriverGlobal
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable (m : Width) (pos : Place) (sk : Answer)
 (policy : EnvironmentData → Uniform2754.Calls.Request) (fuel : ℕ)
 (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
abbrev Script := Data → Cursor (Owner m) (Book m) → (Owner m × Coord → Finset Label) →
 List (Probe.Query (Owner m × Coord))
variable (script : Script m) (offset : ℚ)
 (b : Base) (U : Table) (e : Data) (out : Cursor (Owner m) (Book m))
variable (T : Table) (h : Success m pos sk policy T fuel out)
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
