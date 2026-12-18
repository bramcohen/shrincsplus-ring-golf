import Uniform2754TransportBottomDriverOuterPositionConditional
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
def failure (d : Charge Q) (T : Table) :=
  Lost d.m d.pos d.key d.policy d.fuel d.again d.fs d.pg d.tp d.adv Q d.setup d.sk d.oracle T
def binary (d : Charge Q) : Charge Q := { d with
  f T := if failure d T then 1 else 0
  one T := by split <;> decide
  lost T h := by
    split at h
    · assumption
    exact (lt_irrefl _ h).elim
}
def anyLoss (r : P → Table) : Prop := ∃ p, r p ∈ ok p ∧ failure (fixed z blank p r) (r p)
def batch (p : P) (r : P → Table) := binary (z p r)
theorem loss_covered (r : P → Table) :
    (if anyLoss ok z blank r then (1:ℚ) else 0) ≤
      ∑ p, localCost ok (batch z) blank p r := by
  have nn (p : P) : 0 ≤ localCost ok (batch z) blank p r := by
    simp only [localCost,fixed,batch,binary]
    split
    · split <;> decide
    exact le_rfl
  split
  · rename_i h
    obtain ⟨p,hp,fail⟩ := h
    refine le_trans ?_ (single_le_sum (f:=fun p => localCost ok (batch z) blank p r) (fun p _ => nn p) (mem_univ p))
    simp only [localCost,if_pos hp]
    change 1 ≤ if failure (fixed z blank p r) (r p) then (1:ℚ) else 0
    rw [if_pos fail]
  exact sum_nonneg (fun p _ => nn p)
#print axioms loss_covered
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
