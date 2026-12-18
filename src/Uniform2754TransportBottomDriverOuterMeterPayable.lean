import Uniform2754TransportBottomDriverOuterMeterIssue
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
namespace Services.Network
variable (x : Network) (Q : ℕ) (g : DigGame) (r : Starts) (h : DigTab)
attribute [local irreducible] frame opening
def observed := x.runtime (Q-2) h (opening (config g) r h) frame
def cells := x.rows h (opening (config g) r h)
def baseTable : Table := fun _ => 0
variable (tag : Table → Tape (Q-2) → Prop)
def due (U : Table) := (fair (Q-2)).ev fun d => bill (x.observed Q g r h) (x.cells g r h) Q U d tag baseTable
theorem nonnegative (U : Table) : 0 ≤ x.due Q g r h tag U :=
  mean_nn _ _ (fun d => bill_nn U Q d (x.observed Q g r h) (x.cells g r h) tag baseTable)
theorem capped (U : Table) (L : ℕ) (perm : permitted (Q-2) L) :
    (x.machine (Q-2) U).c.tree.Safe L := under_safe x.c.pg x.c.tp x.c.adv x.c.pk _ _ perm
theorem payable (U : Table) (L : ℕ) (perm : permitted (Q-2) L)
    (fires : ∀ d, tag U d → alarm (x.start (Q-2)) x.specs U Q d (x.feed (Q-2) U) g r h L) :
    (x.machine (Q-2) U).invoice g U Q L r h (x.due Q g r h tag U) := by
  exact Engine.billable (x.machine (Q-2) U) g U Q L r h (x.capped Q U L perm)
    (x.observed Q g r h) (x.cells g r h) tag baseTable (x.wired (Q-2) h U (config g) r) fires
#print axioms payable
end Services.Network
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
