import Uniform2754TransportBottomDriverOuterMeterQuote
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
variable {E I : Type} [Fintype E] [Fintype I]
    (ξ : Law E) (u : E → Supply) (emit : E → Starts → DigTab → I)
def mean (v : I → Table → ℚ) := (inputs ξ u emit).ev fun i => (counting Table).ev (v i)
theorem mean_nn {X : Type} [Fintype X] (μ : Law X) (v : X → ℚ)
    (h : ∀ x, 0 ≤ v x) : 0 ≤ μ.ev v := sum_nonneg fun x _ => mul_nonneg (μ.pos x) (h x)
theorem commute {A B X : Type} [Fintype X] (μ : Law X) (p : ProbComp A) (q : ProbComp B)
    (f : X → A → B → ℝ≥0∞) :
    (expectedValue p fun a => expectedValue q fun b => avg μ fun x => f x a b) =
      avg μ (fun x => expectedValue p fun a => expectedValue q fun b => f x a b) := by
  rw [avg_ev]
  apply congrArg (expectedValue p)
  funext a
  rw [avg_ev]
theorem mean_swap (v : I → Table → ℚ) (h : ∀ i U, 0 ≤ v i U) :
    ENNReal.ofReal (mean ξ u emit v : ℝ) =
      avg ξ (fun e => avg (counting Table) fun U =>
        expectedValue (tab (fun (_ : Message) => (u e).salt)) fun r =>
          expectedValue (tab (fun (_ : Salt × Message) => (u e).answer)) fun H =>
            ENNReal.ofReal (v (emit e r H) U : ℝ)) := by
  rw [mean,←avg_nonneg _ _ (fun i => mean_nn _ _ (h i)),inputs_avg]
  apply congrArg (avg ξ)
  funext e
  rw [←commute]
  simp only [avg_nonneg (counting Table) _ (h _)]
#print axioms mean_swap
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
