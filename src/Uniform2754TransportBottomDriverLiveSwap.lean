import Uniform2754TransportBottomDriverLiveWrapped
import Uniform2754TransportBottomDriverVisible
import Uniform2754TransportBottomDriverJoinData
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}
variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
 (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
 (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel sz (K × Coord)) (δ : Dig) (r : Starts) (T : DigTab)
open Short2755.Primary.RootGame.Alias29.External.Projection (State)
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open OracleComp OracleComp.EvalDist Finset
open scoped ENNReal
abbrev Segment (i : Fin n) (sz : Sizes) (K : Type) := Fin (i.val+1) → Snapshot sz K
variable (L : ℕ) (init : State) (i : Fin n)
def target (p : Segment i sz K) :=
 (p (Fin.last i.val)).bind (observation w a u g)
def struck (p : Segment i sz K) (z : Answer) :=
 ∃ q, target w a u g i p = some q ∧ protectedHit w a q z
end
end Uniform2754.Compiler.Tape
