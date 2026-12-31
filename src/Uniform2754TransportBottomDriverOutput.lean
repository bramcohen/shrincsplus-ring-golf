import Uniform2754TransportBottomDriverTarget
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000
variable {sz : Sizes} {K A : Type}
open Finset
open Uniform2754.Menu (label mass fiber Answer)
variable (w : Layout K) (a : K → Accepted) (u : Setup K A) (T : Table)
 (draw : Output K → Label → Extra) (q : Query) (r : K × Coord → Bool)
def protectedHit (z : Answer) : Prop := w.target a (addr q) = some (label z)
end
end Uniform2754.Compiler
