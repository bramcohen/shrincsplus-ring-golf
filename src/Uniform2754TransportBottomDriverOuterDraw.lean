import Uniform2754TransportBottomDriverOuterLaw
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
variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]

structure Supply where
  salt : ProbComp Salt
  answer : ProbComp (Option _root_.Alias29.Digest.Answer)
def Supply.draw (a : Supply) : ProbComp (Starts × DigTab) := do
  let r ← tab (fun (_ : Message) => a.salt)
  let H ← tab (fun (_ : Salt × Message) => a.answer)
  return (r,H)
variable (ξ : Law E) (u : E → Supply) (emit : E → Starts → DigTab → I)
def inputs : Law I :=
  let p := fun e => (u e).draw
  let s := fun e => Mixed.fixedSample (p e)
  project (Mixed.law ξ p s) fun z => emit z.1 ((s z.1).out z.2).1 ((s z.1).out z.2).2
theorem inputs_avg (f : I → ℝ≥0∞) :
    avg (inputs ξ u emit) f = avg ξ fun e =>
      expectedValue (tab (fun (_ : Message) => (u e).salt)) fun r =>
        expectedValue (tab (fun (_ : Salt × Message) => (u e).answer)) fun H => f (emit e r H) := by
  let p := fun e => (u e).draw
  let s := fun e => Mixed.fixedSample (p e)
  unfold inputs
  rw [project_avg]
  have eq := Mixed.exact_law ξ p s (fun z => f (emit z.1 z.2.1 z.2.2))
  refine eq.symm.trans ?_
  apply congrArg (avg ξ)
  funext e
  simp only [p,Supply.draw,expectedValue_bind,expectedValue_pure]
#print axioms inputs_avg

end Outer
end
end Uniform2754.Compiler.Tape
