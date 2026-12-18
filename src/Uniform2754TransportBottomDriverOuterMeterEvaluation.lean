import Uniform2754TransportBottomDriverOuterMeterRoute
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
variable {sz : Sizes} {K : Type} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

variable (f : Feed sz) (δ : Dig) (r : Starts) (H : DigTab) (z : Common sz) (tt : Place → Spec sz)
  (L : ℕ)
def endingAt := (channel c ss U d f).ending δ r H zeroLabel c.tree [] (fun _ => false) n L emptyCore
def evaluated (i : Fin n) :=
  Meter.revised (gauge c ss U zeroLabel) c.tree (channel c ss U d f) (endingAt c ss U d f δ r H L) n i
variable (route : Routed c ss U d f δ r H z tt) (safe : c.tree.Safe L)
include route safe
theorem eval_at (i : Fin n) :
    ∃ rel, evaluated c ss U d f δ r H L i = observe (snapshot z tt U d i.val, rel) := by
  have h := (channel c ss U d f).states_from_terminal δ r H zeroLabel c.tree n L safe emptyCore
    (tinv_empty _ _ _)
  let p := (service c ss U d f δ r H).machine c.tree
  refine ⟨(p.run zeroLabel i.val).2,?_⟩
  rw [←runs c ss U d f δ r H z tt route]
  exact congrFun h i
theorem tick_pay (b : Table) (i : Fin n) :
    ENNReal.ofReal (price z tt d b U i : ℝ) ≤ Meter.fee (evaluated c ss U d f δ r H L i) := by
  obtain ⟨rel,e⟩ := eval_at c ss U d f δ r H z tt L route safe i
  rw [e,Meter.fee,flat_observe]
  exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (flat_bound z tt U d b i))
theorem tick_mark (i : Fin n) :
    Meter.mark (gauge c ss U zeroLabel) (d i) (evaluated c ss U d f δ r H L i) ↔ mark z tt U d i := by
  obtain ⟨rel,e⟩ := eval_at c ss U d f δ r H z tt L route safe i
  rw [e,mark_observe,mark,nextAt,nextAt,route.targets]
#print axioms tick_pay
#print axioms tick_mark
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
