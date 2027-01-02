import Uniform2754TransportBottomDriverOuterMeterFrames
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
section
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
open Channel
variable (x : Network) (q : ℕ) (h : DigTab) (o : Message → Ticket) (U : Table)

set_option maxRecDepth 1400
attribute [local irreducible] frame opening
variable (d : Tape q) (es : History x.sz) (m : Message)
theorem issue :
    (x.feed q U).issue es m (o m) =
      (response (x.runtime q h o frame) (x.rows h o) U d).sign es m := by
  have cm (v w) : (x.master q v w).choice = x.c.choice := rfl
  have cr (v w) : (x.runtime q v w frame).choice = x.c.choice := rfl
  simp only [feed,response,joined,cm,cr]
  cases e : x.c.choice es m with
  | none => rfl
  | some p =>
    simp only [sb,panel,assemble]
    rw [raw,entry_rt]
    split_ifs <;> rfl
theorem target_rt :
    atQuery (x.start q) x.specs U = atQuery (x.runtime q h o frame) (x.rows h o) U := by
  funext k
  simp only [atQuery,Config.menus,Config.layout,Config.actual,core,start,specs,rows,runtime]
#print axioms issue
end Services.Network
namespace Services.Network
open Channel
variable (x : Network) (q : ℕ) (h : DigTab) (o : Message → Ticket) (U : Table)

attribute [local irreducible] frame opening
theorem tree_rt : (x.start q).tree = (x.runtime q h o frame).tree := by
  simp only [start,Common.tree,runtime]
theorem wired (δ : Dig) (r : Starts) (d : Tape q) :
    Routed (x.start q) x.specs U d (x.feed q U) δ r h (x.runtime q h (opening δ r h) frame)
      (x.rows h (opening δ r h)) := by
  exact {
  tree := tree_rt x q h (opening δ r h)
  targets := target_rt x q h (opening δ r h) U
  ordinary := ordinary x q h (opening δ r h) U d
  framed := framed x q h (opening δ r h) U d
  issue := issue x q h (opening δ r h) U d }
#print axioms wired
end Services.Network
end Joint
end Outer
end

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
