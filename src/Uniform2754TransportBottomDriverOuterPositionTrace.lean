import Uniform2754TransportBottomDriverOuterPositionAdaptive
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
namespace Adaptive
variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} (ok : P → Finset Table)
 (z : P → (P → Table) → Config) (blank : Table) (d : Tape n)
variable (c : Config) (T : Table) (i : Fin n)
def probe (a : ℕ) : Prop :=
 ∃ y, ∃ h : c.actual T c.fuel y,
   let w := c.layout
   let m := c.menus T y h
   let u := c.study T y h
   let t := w.build m u
   let act := c.tests d T y h (physicalDraw w m u T) i
   Action.live w t.excluded act (original t) ∧ (act.view (original t)).2 = a
def debit (p : P) (r : P → Table) (i : Fin n) : Prop :=
 r p ∈ ok p ∧ ∃ a, probe d (frozen z blank p r) (r p) i a
end Adaptive
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
