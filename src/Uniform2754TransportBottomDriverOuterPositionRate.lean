import Uniform2754TransportBottomDriverOuterPositionTrace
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

def price (r : P → Table) (i : Fin n) :=
  if ∃ p, debit ok z blank d p r i then Probe.ceiling else 0
theorem togetherAt (r : P → Table) (trace : Fin n → ℕ) (same : SameTrace ok z blank d r trace)
    (distinct : Function.Injective fun p => (frozen z blank p r).pos) :
    (∑ p, rent ok z blank d p r) ≤ ∑ i, price ok z blank d r i := by
  have nn : 0 ≤ Probe.ceiling := Action.middlePair.ni
  refine le_trans ?_ (one_per_tick Probe.ceiling (fun p i => debit ok z blank d p r i)
    (unique ok z blank d r trace same distinct) (price ok z blank d r) ?_ ?_)
  · apply sum_le_sum
    intro p _
    rw [rent]
    split
    · rename_i live
      apply atPrice
      · intro i; split; exact nn; exact le_rfl
      intro i a e
      rw [if_pos (show debit ok z blank d p r i from ⟨live,a,e⟩)]
    exact sum_nonneg (fun i _ => by split; exact nn; exact le_rfl)
  · intro i; unfold price; split; exact nn; exact le_rfl
  intro p i h
  rw [price,if_pos (show ∃ p, debit ok z blank d p r i from ⟨p,h⟩)]
theorem adaptive_mean (k : P → Prop) (aligned : ∀ p r, (z p r).good = ok p)
    (traces : ∀ r, vector ok r = k → ∃ trace, SameTrace ok z blank d r trace)
    (distinct : ∀ r, Function.Injective fun p => (frozen z blank p r).pos) :
    (∑ r ∈ fiber (vector ok) k, loss ok z blank d r) / (fiber (vector ok) k).card ≤
      (∑ r ∈ fiber (vector ok) k, ∑ i, price ok z blank d r i) / (fiber (vector ok) k).card := by
  refine conditional ok k (loss ok z blank d) (fun r => ∑ i, price ok z blank d r i) ?_
  refine (atMost ok z blank d k aligned).trans ?_
  apply RootGame.mono
  intro r
  unfold only
  split
  · rename_i h
    obtain ⟨trace,same⟩ := traces r h
    exact togetherAt ok z blank d r trace same (distinct r)
  exact le_rfl
#print axioms adaptive_mean
end Adaptive
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
