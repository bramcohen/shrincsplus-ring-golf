import Uniform2754TransportBottomDriverService
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
variable {sz : Sizes} {K A : Type} (w : Layout K) (a : K → Accepted) (u : Setup K A)
 (x : K × Coord → Label) (pg : Programs sz) (sk : SecretKey) (h : Hash)
 (p : Service sz (K × Coord)) (t : Raw sz Bool)
def Matches (q : Query) (o : Output K) :=
 examined a o ∧ middle o ∧ addr q = (w.build a u).keys x (w.read o)
end
end Uniform2754.Compiler
