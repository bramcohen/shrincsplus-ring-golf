import Uniform2754TransportBottomDriverLiveMiddle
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
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal

open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
structure MiddleBlock (q L : ℕ) (row : Row) where
  sz : Sizes
  Index : Type
  SetupType : Type
  layout : Layout Index
  menu : Index → Accepted
  initial : Setup Index SetupType
  extra : Layout.Output Index → Label → Menu.Extra
  task : Raw sz Bool
  channel : Channel sz (Index × Coord)
  game : Game _root_.Alias29.Digest.Answer
  dist : ProbComp (Option _root_.Alias29.Digest.Answer)
  law : 𝒮[accDist (config game)] = 𝒮[dist]
  safe : task.Safe L
  quiet : game.oth = pure false
namespace MiddleBlock
variable {q L : ℕ} {row : Row} (z : MiddleBlock q L row)
def player := players z.layout z.menu z.initial z.extra z.task (gate z.layout) z.channel (n:=q)
def reward (t : Tape q) := middleReward (n:=q) z.layout z.menu z.initial z.extra z.task (gate z.layout) t z.channel
def tableBill := avg (fair q) (fun t => tables z.game z.dist (z.player t) q L (z.reward t))
def terminal (d : Tape q) (r : Starts) (H : DigTab) :=
  (erun (config z.game) r H (z.player d) q L emptyCore).1
def payment (d : Tape q) (r : Starts) (H : DigTab) :=
  readout z.game (z.reward d) (z.terminal d r H)
theorem charged_le :
    z.tableBill ≤ avg (fair q) (Stopped.Reader.posted z.game z.player q L row) :=
  middle_averaged z.layout z.menu z.initial z.extra z.task z.channel z.game L row z.safe z.quiet z.dist z.law
#print axioms charged_le
end MiddleBlock
end
end Uniform2754.Compiler.Tape
