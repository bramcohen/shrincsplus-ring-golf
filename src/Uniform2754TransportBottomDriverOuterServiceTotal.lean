import Uniform2754TransportBottomDriverOuterServiceSignal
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
variable (mask : Table → Table → Mask) (f side main : Table → ℚ) (Q : ℕ)
structure Witness (S : Finset Table) where
 sz : Sizes
 c : Common sz
 ss : Place → Spec sz
 b : Table
 sk : SecretKey
 oracle : Table → Hash
 fee : Table → Tape (Q-2) → ℚ
 tag : Table → Tape (Q-2) → Prop
 events : SignalEvents c ss Q sk oracle S f fee tag
 expenses : ∀ T ∈ S, feeMean Q fee T ≤ side T
 payment : ∀ T ∈ S, (fair (Q-2)).ev (fun t => bill c ss Q T t tag b) ≤ main T
def Witnessed :=
 ∀ R k, let S := chunk mask R k
   (∀ T ∈ S, f T - side T - main T ≤ 0) ∨
   ∃ w : Witness f side main Q S, accepted R w.c w.ss k = S
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
