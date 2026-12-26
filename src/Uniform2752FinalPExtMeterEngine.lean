import Uniform2752FinalPExtMeterBound
import Uniform2754TransportBottomDriverOuterMeterEngine

/-!
Statement and proofs; built by the lead before landing.

Statement first. Module M4b of the comparison build plan (A38), lane IA: the extended-policy twin of `Services.Engine` (OuterMeterEngine). `ExtEngine Mem` has the fields of `Engine` (`sz`, `c`, `ss`, `f : Feed sz`) and
`pol : Table -> ExtPolicy sz Empty Mem` in place of the gauge `meter` (the channel of `Services.channel` is over `Empty x Coord`, so the policy is over `K := Empty`); the definitions `channels`, `driver`, `reward` (the
`rewardExt` of the policy `pol U`), `paid`, `invoice`, and the theorem `posted_total`: `avg (fair (Q-2)) (fun d => tables g dd (a.driver U Q d) (Q-2) L (a.reward U Q d)) <= avg (fair (Q-2)) (Stopped.Reader.posted g (a.driver U Q) (Q-2) L w)`,
by `posted_pay_ext` of ExtMeterBound.
Adapted from `Services.Engine` (meter, channels, driver, reward, paid, invoice, posted_total); changes against the proposal: `f : Feed sz` (the proposal wrote `f : Table -> Tape (Q_len) -> Feed sz`, which does not typecheck);
`pol` is over `Empty`, not `Place x Owner` (the channel is over `Empty x Coord`); `billable` is not twinned: it states `ofReal bill <= readout (Meter.reward ...)` for the flat gauge and is replaced in the extended
route by the hypothesis `cap` of `reader_bound` (module M4c).
Status of the inputs: none (the policy and the feed are data of the structure). Joint satisfiability: as for `ExtPolicy`.
-/
set_option autoImplicit false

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
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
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

structure ExtEngine (Mem : Type) where
  sz : Sizes
  c : Common sz
  ss : Place → Spec sz
  f : Feed sz
  pol : Table → ExtMeterB.ExtPolicy sz Empty Mem

namespace ExtEngine
variable {Mem : Type} (a : ExtEngine Mem) (g : DigGame) (U : Table) (Q : ℕ) (t : Tape (Q - 2))
    (L : ℕ) (r : Starts) (H : DigTab)
def channels := channel a.c a.ss U t a.f
def driver := ((a.channels U Q t).project (a.pol U).x a.c.tree [] (fun _ => false)).player
def reward := ExtMeterB.rewardExt (a.pol U) a.c.tree t (a.channels U Q t)
def paid := Stopped.Reader.readout g (a.reward U Q t)
    (endingAt a.c a.ss U t a.f (config g) r H L)
def invoice (x : ℚ) :=
  ENNReal.ofReal (x : ℝ) ≤ avg (fair (Q - 2)) (fun d => a.paid g U Q d L r H)
theorem posted_total (safe : a.c.tree.Safe L) (quiet : g.oth = pure false)
    (dd : ProbComp (Option _root_.Alias29.Digest.Answer)) (law : 𝒮[accDist (config g)] = 𝒮[dd])
    (w : Windows.Row) :
    avg (fair (Q - 2)) (fun d => tables g dd (a.driver U Q d) (Q - 2) L (a.reward U Q d)) ≤
      avg (fair (Q - 2)) (Stopped.Reader.posted g (a.driver U Q) (Q - 2) L w) :=
  ExtMeterB.posted_pay_ext (a.pol U) a.c.tree g L (a.channels U Q) w safe quiet
    (in_time a.c a.ss U a.f) dd law
#print axioms posted_total
end ExtEngine
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
