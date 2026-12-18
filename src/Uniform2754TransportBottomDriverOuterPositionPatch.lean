import Uniform2754TransportBottomDriverOuterPositionCalls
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
variable {E I : Type} [Fintype E] [Fintype I]
theorem lift_row (x : E → Scene) (y : E × I → Scene)
    (linked : ∀ e i, (y (e,i)).z = (x e).z)
    (Q : ℕ) (a : ∀ t, PhysicalData y Q t) (t : InputAt (E × I)) :
    (tablesOf y Q a t).cfg.good = (x t.1.1).z.good :=
  (keepSet y Q a t).trans (congrArg Config.good (linked t.1.1 t.1.2))
open Strong2754.Fresh
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency true
theorem attached_z (s : Scene) (i : FibTab) : (Strong2754.Fresh.attach s i).z = s.z := by
  cases s
  rfl
theorem fresh_z (x : E → Scene) (e : E) (i : FibTab) : (freshScenes x (e,i)).z = (x e).z := by
  exact attached_z (x e) i
theorem good_projection (x : E → Scene) (Q : ℕ) (a : ∀ t, PhysicalData (freshScenes x) Q t) :
    ∀ t, (tablesOf (freshScenes x) Q a t).cfg.good = (x t.1.1).z.good :=
  lift_row x (freshScenes x) (fresh_z x) Q a
#print axioms good_projection
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
