import Uniform2752FinalPExtMeterEngine
import Uniform2754TransportBottomDriverOuterMeterQuote

/-!
Statement and proofs; built by the lead before landing.

Statement first. Module M4c of the comparison build plan (A38), lane IA: the extended-policy twin of `Services.Engine.perTape`, `nonnegative_quote`, `reader_bound` (OuterMeterQuote). With `ExtEngine Mem` of
Uniform2752FinalPExtMeterEngine: `perTape` (the expected `charge` of the sampled run of `a.driver U Q t`), `nonnegative_quote : 0 <= a.perTape g U Q L w t`, and
`reader_bound (safe) (quiet) (dd) (law) (m) (cap : forall r H, a.invoiceE g U Q L r H (m r H))`, with `paidE`/`invoiceE` the invoice read at the end state of the run of `a.driver` (`erun ... .1`, as `posted_total` integrates it; `ExtEngine.paid` of the engine module reads `endingAt`, the end state of the flat gauge, which is another run): the expected `ofReal (m r H)` over the two random tables is at most `ofReal ((fair (Q-2)).ev (a.perTape g U Q L w))`.
Adapted from OuterMeterQuote (landed); the only change is `Engine` to `ExtEngine Mem` (the proofs are those of the landed file, `posted_total` being the extended one).
Status of the inputs: `cap` is the bill hypothesis, status (c) (the policy-specific accounting of the extended meter); the rest none. Joint satisfiability: as in the landed `reader_bound`.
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
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000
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
attribute [local irreducible] Services.ExtEngine.reward Services.ExtEngine.driver Services.ExtEngine.channels
namespace Services.ExtEngine
variable {Mem : Type} (a : ExtEngine Mem) (g : DigGame) (U : Table) (Q L : ℕ) (w : Windows.Row)
def paidE (t : Tape (Q-2)) (r : Starts) (H : DigTab) :=
  Stopped.Reader.readout g (a.reward U Q t)
    (erun (config g) r H (a.driver U Q t) (Q-2) L emptyCore).1
def invoiceE (r : Starts) (H : DigTab) (x : ℚ) :=
  ENNReal.ofReal (x : ℝ) ≤ avg (fair (Q-2)) (fun d => a.paidE g U Q L d r H)
def perTape (t : Tape (Q-2)) :=
  (sample g (a.driver U Q t) (Q-2) L w).law.ev (Stopped.charge g (a.driver U Q t) (Q-2) L w)
theorem nonnegative_quote (t : Tape (Q-2)) : 0 ≤ a.perTape g U Q L w t := by
  refine sum_nonneg fun j _ => mul_nonneg ((sample g (a.driver U Q t) (Q-2) L w).law.pos j) ?_
  let v := (sample g (a.driver U Q t) (Q-2) L w).out j
  have h := rates g (v.1++v.2.1)
  exact add_nonneg (bounds h.1 h.2.1 _).1 (leaveNN _ _ _ _ _ _)
theorem reader_bound (safe : a.c.tree.Safe L) (quiet : g.oth = pure false)
    (dd : ProbComp (Option _root_.Alias29.Digest.Answer)) (law : 𝒮[accDist (config g)] = 𝒮[dd])
    (m : Starts → DigTab → ℚ)
    (cap : ∀ r H, a.invoiceE g U Q L r H (m r H)) :
    (expectedValue (tab (fun (_ : Message) => (config g).r0Dist)) fun r =>
      expectedValue (tab (fun (_ : Salt × Message) => dd)) fun H => ENNReal.ofReal (m r H:ℝ)) ≤
      ENNReal.ofReal ((fair (Q-2)).ev (a.perTape g U Q L w):ℝ) := by
  rw [←avg_nonneg _ _ (a.nonnegative_quote g U Q L w)]
  refine le_trans ?_ (a.posted_total g U Q L safe quiet dd law w)
  unfold Stopped.Reader.tables
  rw [avg_ev]
  apply expectedValue_mono
  intro r
  rw [avg_ev]
  refine expectedValue_mono _ (fun H => ?_)
  have h := cap r H
  unfold ExtEngine.invoiceE ExtEngine.paidE at h
  exact h
#print axioms reader_bound
end Services.ExtEngine
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
