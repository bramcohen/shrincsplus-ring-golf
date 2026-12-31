import Uniform2754TransportBottomDriverOuterServiceActual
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
variable {P X V : Type} [DecidableEq (X → V)] [DecidableEq P] [DecidableEq X] [Fintype P] [Fintype X] [Fintype V]
 (sel : X → P) (S : Finset (X → V)) (hs : Stable sel S)
 (mask : (X → V) → P → Prop) (ok : P → Finset (X → V))
 (coupled : ∀ r : P → X → V, (∀ p, r p ∈ S) → mask (diagonal sel r) = vector ok r)
 (k : P → Prop)
def sliceGood := S.filter (fun U => mask U = k)
include hs coupled
end Services
namespace Services
variable {sz : Sizes} (R : Table) (c : Common sz) (ss : Place → Spec sz) (k : Place → Prop)
def accepted := sliceGood (surroundings R) (actualMask c ss) k
set_option backward.isDefEq.respectTransparency true
end Services
namespace Services
open Search
variable {U T : Table} {p : Place} {m : Width} {sk : Menu.Answer}
 {policy : Bottom.EnvironmentData → Calls.Request} {fuel : ℕ} {y : Cursor (Owner m) (Book m)}
end Services
namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable {U T : Table} {p : Place}
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
