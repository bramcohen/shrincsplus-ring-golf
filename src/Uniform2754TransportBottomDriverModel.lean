import Uniform2754TransportBottomDriverJoinData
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
open Short2755.Primary.RootGame.Alias29.External.Stopped
open Short2755.Primary.RootGame
open Short2755 Short2755.Primary
open Windows RateAudit Counter92
structure Model (Q : ℕ) where
 cfg : Config
 sk : SecretKey
 oracle : Table → Hash
 reward : Table → ℚ
 rest : Table → Tape (Q-2) → ℚ
 remaining : cfg.Remaining Q sk oracle reward rest
 mass : ℕ
 covers : cfg.good.card ≤ mass
namespace Model
variable {Q : ℕ} (b : Model Q)
end Model
end
end Uniform2754.Compiler.Tape
