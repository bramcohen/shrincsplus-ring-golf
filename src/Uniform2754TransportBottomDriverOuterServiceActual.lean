import Uniform2754TransportBottomDriverOuterServiceAddress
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
variable (R : Table)
variable (r : Place → Table) (h : ∀ p k, ¬LocalKey k → r p k = R k)
 (m : Width) (p : Place) (sk : Menu.Answer)
 (policy : Bottom.EnvironmentData → Calls.Request) (fuel : ℕ)
include h in
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz)
def actualMask (U : Table) (i : Place) : Prop := U ∈ bits c ss i
include h in
end Services
namespace Services
variable {P X V : Type} [DecidableEq P] [DecidableEq X] [Fintype P] [Fintype X] [Fintype V]
 (sel : X → P) (S : Finset (X → V)) (hs : Stable sel S)
 (mask : (X → V) → P → Prop) (ok : P → Finset (X → V))
 (coupled : ∀ r : P → X → V, (∀ p, r p ∈ S) → mask (diagonal sel r) = vector ok r)
 (k : P → Prop)
include hs coupled
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
