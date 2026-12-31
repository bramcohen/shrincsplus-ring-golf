import Uniform2754HighSourceRatesJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable (k : Fin 3) (t d : ℕ) (r : Site)
def pin (P : Ticket → Prop) (x : Ticket) := P x ∧ (Event.path k x).site (t+d)=r
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
