import Uniform2754TransportBottomDriverAction
import Uniform2754TransportBottomDriverScore
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable (m : Width) (pos : Place) (sk : Answer)
 (policy : EnvironmentData → Uniform2754.Calls.Request) (fuel : ℕ)
 (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
abbrev Posted (n : ℕ) := Data → Cursor (Owner m) (Book m) → (Owner m × Coord → Finset Label) →
 Fin n → Action (Owner m × Coord)
variable {n : ℕ} (p : Posted m n)
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
