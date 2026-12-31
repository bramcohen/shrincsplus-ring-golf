import Uniform2754TransportBottomDriverLiveCost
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
variable (other : Tape n → CoreState → Prop) (fee : Tape n → CoreState → ℚ)
    (game : Game _root_.Alias29.Digest.Answer) (row : Row) (L : ℕ)
def joinedReward (t : Tape n) : Reward Message _root_.Alias29.Digest.Answer where
  hit y := other t y ∨ (middleReward w a u draw pg g t c).hit y
  fee y := (middleReward w a u draw pg g t c).fee y + ENNReal.ofReal (fee t y:ℝ)
def players (t : Tape n) :=
  ((wrapped w a u draw g t c).project (original (w.build a u)) pg [] (fun _ => false)).player
local notation "AA" => players w a u draw pg g c (n:=n)
local notation "RR" => joinedReward w a u draw pg g c other fee


end
end Uniform2754.Compiler.Tape
