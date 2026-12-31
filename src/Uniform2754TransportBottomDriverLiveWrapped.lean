import Uniform2754TransportBottomDriverLivePay
import Uniform2754TransportBottomDriverMiddleReadout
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
open Channel.Live OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (run)
open scoped ENNReal
def startRun (L : ℕ) (s : State) :=
 run δ ((wrapped w a u draw g d c).project (original (w.build a u)) pg [] (fun _ => false)).player n L s
def before (i : Fin n) (f : CoreState) (k : Fin (i.val+1)) :=
 rebuilt w a u pg (wrapped w a u draw g d c) f n ⟨k.val,k.isLt.trans_le i.isLt⟩
end
end Uniform2754.Compiler.Tape
