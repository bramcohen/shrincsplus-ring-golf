import Uniform2754TransportBottomDriverOuterPositionDebit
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
variable {P A : Type} [DecidableEq P] [Fintype P] [Fintype A] [Nonempty A]
variable (ok : P → Finset A)
theorem aggregate (k : P → Prop) (cost bill : P → (P → A) → ℚ)
    (idle : ∀ p r, r p ∉ ok p → cost p r ≤ bill p r)
    (active : ∀ p r, (∑ t ∈ ok p, cost p (Function.update r p t)) ≤
      ∑ t ∈ ok p, bill p (Function.update r p t))
    (event total : (P → A) → ℚ)
    (cover : ∀ r, vector ok r = k → event r ≤ ∑ p, cost p r)
    (bound : ∀ r, vector ok r = k → (∑ p, bill p r) ≤ total r) :
    (counting (P → A)).ev (only ok k event) ≤ (counting (P → A)).ev (only ok k total) := by
  have commute (f : P → (P → A) → ℚ) :
      (counting (P → A)).ev (only ok k fun r => ∑ p, f p r) =
        ∑ p, (counting (P → A)).ev (only ok k (f p)) := by
    simp only [Law.ev]
    rw [sum_comm (s:=univ (α:=P))]
    apply sum_congr rfl
    intro r _
    by_cases h : vector ok r = k <;> simp [only,h,mul_sum]
  refine le_trans (b:=(counting (P → A)).ev (only ok k (fun r => ∑ p, cost p r))) (RootGame.mono _ ?_) ?_
  · intro r
    unfold only
    split
    · exact cover _ ‹_›
    exact le_rfl
  rw [commute]
  refine (sum_le_sum (fun p _ => debit ok k p (cost p) (bill p) (idle p) (active p))).trans ?_
  rw [←commute]
  apply RootGame.mono
  intro r
  unfold only
  split
  · exact bound _ ‹_›
  exact le_rfl
#print axioms aggregate
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
