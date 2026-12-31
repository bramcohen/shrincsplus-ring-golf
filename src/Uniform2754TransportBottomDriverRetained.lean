import Uniform2754TransportBottomDriverPair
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
variable (w : Layout K) (a : K → Accepted) (u : Setup K A) (T : Table)
 (draw : Output K → Label → Extra) (p : Service sz (K × Coord)) (t : Raw sz Bool)
def physicalDraw (o : Output K) (_ : Label) :=
 Menu.extra (T ((w.build a u).cell (original (w.build a u)) (w.read o)))
end
end Uniform2754.Compiler
