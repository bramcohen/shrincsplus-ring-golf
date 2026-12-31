import Uniform2754TransportBottomDriverOuterMeterEngine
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
structure Audit (E I : Type) (Q : ℕ) where
 supply : E → Supply
 emit : E → Starts → DigTab → I
 block : E → Table → Engine
 mask : I → Table → Table → Mask
 reward : I → Table → ℚ
 side : I → Table → ℚ
 main : I → Table → ℚ
 accepted : ∀ i, Witnessed (mask i) (reward i) (side i) (main i) Q
namespace Audit
variable {E I : Type} [Fintype E] [Fintype I] {Q : ℕ} (a : Audit E I Q) (ξ : Law E)
 (g : E → DigGame) (L : ℕ) (w : Windows.Row)
end Audit
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
