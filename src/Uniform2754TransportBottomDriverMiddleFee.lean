import Uniform2754TransportBottomDriverMiddlePoint
import Uniform2754TransportBottomDriverModel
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
namespace Config
variable (z : Config) (Q : ℕ) (sk : SecretKey) (oracle : Table → Hash)
 (T : Table) (out : z.Outcome) (h : z.actual T z.fuel out)
 (d : Tape (Q-2)) (U : Table)
variable (reward : Table → ℚ) (tag : Table → Tape (Q-2) → Prop) (fee : Table → Tape (Q-2) → ℚ)
def residual (T : Table) (d : Tape (Q-2)) :=
 fee T d + flag (tag T d ∨ z.outputs d T = 1)
end Config
end
end Uniform2754.Compiler.Tape
