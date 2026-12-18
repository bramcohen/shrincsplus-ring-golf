import Uniform2754TransportBottomDriverLiveActive
import Uniform2754TransportBottomDriverLiveAveraged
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

local notation "AA" => players w a u draw pg (gate w) c (n:=n)
local notation "RR" => fun t : Tape n => middleReward w a u draw pg (gate w) t c
theorem middle_fixed (row : Row) (safe : pg.Safe L) (quiet : game.oth = pure false) :
    FixedLists (fair n) game AA n L row RR := by
  intro b e _ _
  let y : State := initSt b e
  let V := fun t : Tape n => wrapped w a u draw (gate w) t c
  have bound := bounded w a u game (b++e) quiet n pg L [] (fun _ => false) y False V
    (wrapped_timed w a u draw c)
  have he : ¬ seenMain game.covered (b++e) y := by simp [y,initSt,seenMain,emptyCore]
  rw [reserve,if_neg (by simp [he])] at bound
  refine le_trans ?_ bound
  unfold pathAvg
  apply avg_mono
  intro t
  unfold path EV
  apply expectedValue_mono
  intro z
  exact (active_eq w a u draw pg t c game L b e safe z).symm.le

theorem middle_averaged (row : Row) (safe : pg.Safe L) (quiet : game.oth = pure false)
    (dd : ProbComp (Option _root_.Alias29.Digest.Answer)) (eq : 𝒮[accDist (config game)] = 𝒮[dd]) :
    avg (fair n) (fun t => tables game dd (AA t) n L ((RR) t)) ≤
      avg (fair n) (Stopped.Reader.posted game AA n L row) :=
  averaged _ _ _ _ _ _ _ _ eq (middle_fixed w a u draw pg c game L row safe quiet)
#print axioms middle_averaged
end
end Uniform2754.Compiler.Tape
