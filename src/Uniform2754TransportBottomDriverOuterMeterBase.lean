import Uniform2754TransportBottomDriverOuterServiceTotal
namespace Uniform2754.Compiler.Tape.Outer.Joint.Meter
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
structure Gauge (K : Type) where
 x : K × Coord → Label
 predict : Query → Option Label
 off : ∀ q, Outside (addr q) → predict q = none
variable (J : Gauge K)
variable (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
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
variable (U : Tape (n+1) → Channel sz (K × Coord))
def unitFee (s : Snapshot sz K) : ℚ :=
 match s with
 | none => 0
 | some p => if Outside (request p.1) then 0 else Menu.Transport.Probe.ceiling
def fee (s : Snapshot sz K) := ENNReal.ofReal (unitFee s:ℝ)
def nextLabel (s : Snapshot sz K) := s.bind (fun p => (Run.askAt p.1).bind J.predict)
def mark (z : Answer) (s : Snapshot sz K) := nextLabel J s = some (Menu.label z)
def finalPay (y : State) (l : States sz K) :=
 (∑ i : Fin n, fee l[i.val]?) +
 (if (past ∨ ∃ i, mark J (d i) l[i.val]?) ∨ seenMain game.covered C y then 1 else 0)
def pathAvg :=
 avg (fair n) (fun t => path (config game) (V t) J.x frame pg es rel n L init
  (finalPay J t game C past))
end
end Uniform2754.Compiler.Tape.Outer.Joint.Meter
