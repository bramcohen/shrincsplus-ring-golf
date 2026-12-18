import Uniform2754TransportBottomDriverOuterMeterReader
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
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
open Channel
abbrev DigGame := Game _root_.Alias29.Digest.Answer
structure Engine where
  sz : Sizes
  c : Common sz
  ss : Place → Spec sz
  f : Feed sz
namespace Engine
variable (a : Engine) (g : DigGame) (U : Table) (Q : ℕ) (t : Tape (Q-2))
    (L : ℕ) (r : Starts) (H : DigTab)
def meter := gauge a.c a.ss U zeroLabel
def channels := channel a.c a.ss U t a.f
def driver := Meter.player (a.meter U) a.c.tree (a.channels U Q) t
def reward := Meter.reward (a.meter U) a.c.tree t (a.channels U Q t)
def paid := Stopped.Reader.readout g (a.reward U Q t)
    (endingAt a.c a.ss U t a.f (config g) r H L)
def invoice (x : ℚ) :=
  ENNReal.ofReal (x:ℝ) ≤ avg (fair (Q-2)) (fun d => a.paid g U Q d L r H)
theorem billable (safe : a.c.tree.Safe L) (z : Common a.sz) (tt : Place → Spec a.sz)
    (tag : Table → Tape (Q-2) → Prop) (b : Table)
    (wired : ∀ d : Tape (Q-2), Routed a.c a.ss U d a.f (config g) r H z tt)
    (hit : ∀ d, tag U d → alarm a.c a.ss U Q d a.f g r H L) :
    a.invoice g U Q L r H ((fair (Q-2)).ev (fun t => bill z tt Q U t tag b)) := by
  unfold invoice
  rw [←avg_nonneg _ _ (fun t => bill_nn U Q t z tt tag b)]
  exact avg_mono _ (fun t => to_reader a.c a.ss U Q t a.f g r H z tt L (wired t) safe tag b (hit t))
theorem posted_total (safe : a.c.tree.Safe L) (quiet : g.oth = pure false)
    (dd : ProbComp (Option _root_.Alias29.Digest.Answer)) (law : 𝒮[accDist (config g)] = 𝒮[dd])
    (w : Windows.Row) :
    avg (fair (Q-2)) (fun d => tables g dd (a.driver U Q d) (Q-2) L (a.reward U Q d)) ≤
      avg (fair (Q-2)) (Stopped.Reader.posted g (a.driver U Q) (Q-2) L w) :=
  Meter.posted_pay (a.meter U) a.c.tree g L (a.channels U Q) w safe quiet
    (in_time a.c a.ss U a.f) dd law
#print axioms billable
#print axioms posted_total
end Engine
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
