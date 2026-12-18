import Uniform2754TransportBottomDriverLiveTimed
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

variable (U : Tape (n+1) → Channel sz (K × Coord))
def winNext (z : Answer) := past ∨ atMark w a u z (some ((pg,es),rel))

theorem expose {Y : Type} (dist : ProbComp Y) (next : Answer → Y → RunState sz (K × Coord))
    (future : Y → State) (l : ℕ)
    (branch : ∀ z (d : Tape n),
      path (config game) (U (put z d)) (original (w.build a u)) frame pg es rel (n+1) L init
        (finalPay w a u (put z d) game C past) =
      expectedValue dist (fun y => path (config game) (U (put z d)) (original (w.build a u)) frame
        (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
        (front pg es rel (finalPay w a u (put z d) game C past)))) :
    pathAvg w a u pg game C L es rel init past U =
    atFee w a u (some ((pg,es),rel)) + avg singleDraw (fun z => expectedValue dist fun y =>
      pathAvg w a u (next z y).1.1 game C l (next z y).1.2 (next z y).2 (future y)
        (winNext w a u pg es rel past z) (tailChannel U z)) := by
  unfold pathAvg
  rw [avg_put,←avg_const singleDraw (atFee w a u (some ((pg,es),rel))),←avg_add]
  apply congrArg (avg singleDraw)
  funext z
  have eq (d : Tape n) : front pg es rel (finalPay w a u (put z d) game C past) =
      fun y l => atFee w a u (some ((pg,es),rel)) +
        finalPay w a u d game C (winNext w a u pg es rel past z) y l := by
    funext y l'
    exact final_front w a u d game C es rel past z pg y l'
  simp only [branch z,eq]
  simp only [path,EV,expectedValue_add,ev_const,avg_add,avg_const]
  congr 1
  exact avg_ev (fair n) dist (fun t y => path (config game) (U (put z t)) (original (w.build a u)) frame
    (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
    (finalPay w a u t game C (winNext w a u pg es rel past z)))
#print axioms expose
end
end Uniform2754.Compiler.Tape
