import Uniform2754TransportBottomDriverOuterServiceTransfer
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
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable (R : Table) (c : Common sz) (ss : Place → Spec sz) (k : Place → Prop) (d : Tape n)
def answers (U : Table) := commonRun c ss d (fun _ => U)
theorem equivalent (r : Place → Table) (hr : ∀ p l, ¬LocalKey l → r p l = R l) :
    answers c ss d (readAll r) = commonRun c ss d r := by
  have e : assemble c ss d (fun _ => readAll r) = assemble c ss d r := by
    funext p
    exact entry_same c (ss p) d (read_local r p)
      (fun l hl => (hr (owner l) l hl).trans (hr p l hl).symm)
      (fun y => actual_iff R r hr _ p _ _ _ y)
  exact congrArg (fun parts => (joined c.fallback c.choice parts).driver c.tree) e
theorem trace_mean (f : Run → ℚ) :
    (∑ T ∈ accepted R c ss k, f (answers c ss d T)) / (accepted R c ss k).card =
    (∑ r ∈ rows R c ss k, f (commonRun c ss d r)) / (rows R c ss k).card := by
  refine (physical R c ss k (fun U => f (answers c ss d U))).trans ?_
  apply congrArg (fun x : ℚ => x / (rows R c ss k).card)
  apply sum_congr rfl
  intro r hr
  simp only [rows,band,mem_filter,surroundings_mem] at hr
  exact congrArg f (equivalent R c ss d r hr.2)
#print axioms equivalent
#print axioms trace_mean
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
