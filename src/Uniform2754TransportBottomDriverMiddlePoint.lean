import Uniform2754TransportBottomDriverMiddleBlock
import Uniform2754TransportBottomDriverMiddleReadout
import Uniform2754TransportBottomDriverUnderCap
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
namespace Config
variable (z : Config) {n : ℕ} (d : Tape n) (T : Table) (out : z.Outcome)
    (h : z.actual T z.fuel out)

open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel z.sz (Owner z.m × Coord)) (δ : Dig) (r : Starts) (H : DigTab)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open Short2755 Short2755.Primary
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
variable (game : Game _root_.Alias29.Digest.Answer) (row : Row) (L : ℕ)
    (adv : Adversary z.sz) (cut : z.adv = underCap adv n) (perm : permitted n L)
    (dist : ProbComp (Option _root_.Alias29.Digest.Answer)) (law : 𝒮[accDist (config game)] = 𝒮[dist])
    (quiet : game.oth = pure false)

def block (cut : z.adv = underCap adv n) (perm : permitted n L)
    (law : 𝒮[accDist (config game)] = 𝒮[dist]) (quiet : game.oth = pure false) : MiddleBlock n L row where
  sz := z.sz
  Index := Owner z.m
  SetupType := Layout.Tape
  layout := z.layout
  menu := z.menus T out h
  initial := z.study T out h
  extra := physicalDraw z.layout (z.menus T out h) (z.study T out h) T
  task := compile z.pg z.adv z.tp (z.cfg T out h).2
  channel := c
  game := game
  dist := dist
  law := law
  safe := by rw [cut]; exact under_safe _ _ _ _ _ _ perm
  quiet := quiet


local notation "B" => z.block T out h c game row L adv dist cut perm law quiet (n:=n)
end Config
end
end Uniform2754.Compiler.Tape
