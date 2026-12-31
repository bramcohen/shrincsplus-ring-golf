import Uniform2754TransportBottomDriverOuterPack
import Uniform2754TransportBottomDriverMiddleFee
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
open Channel
abbrev InputAt (E : Type) := E × Starts × DigTab
variable {E : Type} [Fintype E] (ξ : Law E) (x : E → Scene) (Q : ℕ)
def sampled (y : InputAt E) := (x y.1).useAt (Q-2) y.2.1 y.2.2
def detected (y : InputAt E) (T : Table) (t : Tape (Q-2)) := (x y.1).hit (Q-2) T y.2.1 y.2.2 t
structure PhysicalData (x : E → Scene) (Q : ℕ) (y : InputAt E) where
 sk : SecretKey
 oracle : Table → Hash
 reward : Table → ℚ
 fee : Table → Tape (Q-2) → ℚ
 remaining : (sampled x Q y).Remaining Q sk oracle reward
  ((sampled x Q y).residual Q (detected x Q y) fee)
variable (a : ∀ y, PhysicalData x Q y)
end Outer
end
end Uniform2754.Compiler.Tape
