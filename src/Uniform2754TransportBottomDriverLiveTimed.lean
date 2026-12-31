import Uniform2754TransportBottomDriverLiveReserve
import Uniform2754TransportBottomDriverLivePath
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
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Channel.Live
variable (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer)
 (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (init : State) (past : Prop)
variable (V : Tape n → Channel sz (K × Coord))
structure Timed (j : ℕ) : Prop where
 agree : ∀ (i : Fin n) (h : History sz), h.length = j + i.val → ∀ d e : Tape n, d i = e i →
  (V d).grant h = (V e).grant h ∧ (V d).payload h = (V e).payload h ∧
  (V d).fiber h = (V e).fiber h ∧ (V d).other h = (V e).other h
variable (U : Tape (n+1) → Channel sz (K × Coord))
def pathAvg :=
 avg (fair n) (fun t => path (config game) (V t) (original (w.build a u)) frame pg es rel n L init
  (finalPay w a u t game C past))
open Uniform2754.Menu.Transport (packet Read Field)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg words)
open ShrincsGolfCandidate.S2795.Wire
def Outside (j : ℕ) := ∀ b v (y : Read Menu.Half), j ≠ packet b v y
end
end Uniform2754.Compiler.Tape
