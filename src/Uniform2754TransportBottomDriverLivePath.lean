import Uniform2754TransportBottomDriverLivePay
namespace Uniform2754.Compiler.Channel.Live
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig State)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
variable {b c f : CoreState} {s : State} (d : Dig) (r : Salt) (m : Message)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout
variable {sz : Sizes} {D : Type} (c : Channel sz D) (x : D → Label)
 (decode : Query → Option (Salt × Message))
 (t : Raw sz Bool) (es : History sz) (rel : D → Bool)
 (n L j : ℕ) (state : State) (F : State → List (RunState sz D) → ℝ≥0∞)
def path := EV d n L state (c.proj x decode t es rel).player (fun y =>
 F y (c.prefixOf x decode (fun z => digestAt y.core z.1 z.2) (signedAt y.core) n t es rel L))
end
end Uniform2754.Compiler.Channel.Live
