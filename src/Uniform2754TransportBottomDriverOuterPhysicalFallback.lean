import Uniform2754TransportBottomDriverOuterPhysicalLinked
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
attribute [local irreducible] frame opening
set_option maxRecDepth 1300
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (U : Table) {q : ℕ} (d : Tape q)
    (b : Replies sz)
theorem fallback_panel : panel {c with fallback := b} ss U d = panel c ss U d := by
  funext p
  unfold panel assemble entry
  rfl
theorem fallback_read_eq (es : History sz) (k : Query) (h : b.read es k = c.fallback.read es k) :
    (response {c with fallback := b} ss U d).read es k = (response c ss U d).read es k := by
  unfold response
  rw [fallback_panel]
  simp only [joined,h]
theorem fallback_sign (es : History sz) (m : Message) (h : b.sign es m = c.fallback.sign es m) :
    (response {c with fallback := b} ss U d).sign es m = (response c ss U d).sign es m := by
  unfold response
  rw [fallback_panel]
  simp only [joined,h]
#print axioms fallback_read_eq
#print axioms fallback_sign
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
