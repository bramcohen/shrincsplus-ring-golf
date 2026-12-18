import Uniform2754TransportBottomDriverOuterUniform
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

theorem commute {A B : Type} (μ : Law I) (a : ProbComp A) (b : ProbComp B) (f : I → A → B → ℝ≥0∞) :
    (expectedValue a fun x => expectedValue b fun y => avg μ fun i => f i x y) =
      avg μ fun i => expectedValue a fun x => expectedValue b (f i x) := by
  rw [avg_ev μ a (fun i x => expectedValue b (f i x))]
  apply congrArg (expectedValue a)
  funext x
  exact (avg_ev μ b (fun i => f i x)).symm
variable {Q L : ℕ} {w : Row} (ξ : Law E) (u : E → Supply) (emit : E → Starts → DigTab → I)
    (b : I → Model Q) (block : E × Table → MiddleBlock (Q-2) L w)
def pick (j : E × Table) (r : Starts) (H : DigTab) := select b (emit j.1 r H) j.2

theorem reindex (mass : ∀ i, (b i).mass = Fintype.card Table)
    (salt : ∀ j, (config (block j).game).r0Dist = (u j.1).salt)
    (answer : ∀ j, (block j).dist = (u j.1).answer)
    (f : Test I Q) (nn : ∀ i T t, 0 ≤ f i T t) :
    ENNReal.ofReal (meanOf (inputs ξ u emit) b f:ℝ) =
      avg (together ξ (counting Table)) (fun j => billMap (block j) (pick emit b j) f) := by
  rw [mean_avg _ _ mass f nn,inputs_avg,together_avg]
  apply congrArg (avg ξ)
  funext e
  rw [commute (counting Table) _ _ (fun T r H => avg (fair (Q-2)) fun t =>
    weighted f (select b (emit e r H) T) t)]
  apply congrArg (avg (counting Table))
  funext T
  rw [commute (fair (Q-2)) _ _ (fun t r H => weighted f (select b (emit e r H) T) t)]
  simp only [billMap,pick,salt,answer]
#print axioms reindex

end Outer
end
end Uniform2754.Compiler.Tape
