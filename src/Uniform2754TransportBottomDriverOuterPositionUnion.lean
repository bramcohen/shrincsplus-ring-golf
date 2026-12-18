import Uniform2754TransportBottomDriverOuterPositionLoss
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
variable {P : Type} [Fintype P] [DecidableEq P] {Q : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Charge Q) (blank : Table)
theorem union_billed (fallback : (P → Table) → Fin (Q-2) → Action.Pair)
    (k : P → Prop) (aligned : Aligned ok z)
    (event rest : (P → Table) → ℚ)
    (cover : ∀ r, vector ok r = k → event r ≤
      (if anyLoss ok z blank r then (1:ℚ) else 0) + (∑ i, foreignRent ok z blank fallback r i) + rest r)
    (distinct : ∀ r, Function.Injective (fun p => (fixed z blank p r).pos))
    (agree : ∀ r, vector ok r = k → Coherent ok z blank r) :
    (∑ r ∈ fiber (vector ok) k, event r) / (fiber (vector ok) k).card ≤
      (∑ r ∈ fiber (vector ok) k, jointBill ok z blank fallback rest r) / (fiber (vector ok) k).card := by
  refine billed ok (batch z) blank fallback k aligned event rest ?_ distinct agree
  intro r h
  exact (cover r h).trans (add_le_add (add_le_add (loss_covered ok z blank r) le_rfl) le_rfl)
#print axioms union_billed
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
