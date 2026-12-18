import Uniform2754TransportBottomDriverOuterPositionSum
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
variable {P E : Type} [DecidableEq P] [Fintype P] [Fintype E]
    (ok : P → Finset Table) (p : P) (r : P → Table)
def maskAt (T : Table) := vector ok (Function.update r p T)
def won := Function.update (vector ok r) p True
theorem success_iff (T : Table) : maskAt ok p r T = won ok p r ↔ T ∈ ok p := by
  constructor
  · intro h
    have hp := congrFun h p
    simpa only [maskAt,won,vector,Function.update_self,eq_iff_iff,iff_true] using hp
  exact step ok p r T
variable (μ : Law E) (x : E → Scene) (Q : ℕ) (a : ∀ y, PhysicalData x Q y)
theorem covers (k : P → Prop) (cost : (P → Table) → ℚ)
    (miss : ∀ y, y p ∉ ok p → cost y ≤ 0)
    (same : ∀ e, (x e).z.good = ok p)
    (pos : ∀ T ∈ ok p, cost (Function.update r p T) ≤ (draws μ x).ev (fun i => (a i).reward T)) :
    Covers μ x Q a (maskAt ok p r) k (fun T => cost (Function.update r p T)) := by
  by_cases h : k = won ok p r
  · subst k
    right
    constructor
    · intro e T
      rw [success_iff,←same e]
      simp only [Config.good,successes,mem_filter,mem_univ,true_and]
    · intro T ht
      simp only [fiber,mem_filter,mem_univ,true_and] at ht
      exact pos T ((success_iff ok p r T).mp ht)
  left
  intro T ht
  simp only [fiber,mem_filter,mem_univ,true_and] at ht
  apply miss
  rw [Function.update_self]
  intro hs
  exact h (ht.symm.trans ((success_iff ok p r T).mpr hs))
#print axioms covers
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
