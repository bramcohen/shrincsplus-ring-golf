import Uniform2754TransportBottomDriverOuterPositionUnion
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
def frozen (p : P) (r : P → Table) := z p (Function.update r p blank)
def amount (p : P) (r : P → Table) :=
  if r p ∈ ok p then (frozen z blank p r).guesses d (r p) else 0
def rent (p : P) (r : P → Table) :=
  if r p ∈ ok p then (frozen z blank p r).expense d (r p) else 0
def Contains (p : P) (r : P → Table) : Prop :=
  r p ∈ ok p ∧ 1 ≤ (frozen z blank p r).guesses d (r p)
def loss (r : P → Table) : ℚ := if ∃ p, Contains ok z blank d p r then 1 else 0
theorem atMost (k : P → Prop) (aligned : ∀ p r, (z p r).good = ok p) :
    (counting (P → Table)).ev (only ok k (loss ok z blank d)) ≤
      (counting (P → Table)).ev (only ok k fun r => ∑ p, rent ok z blank d p r) := by
  refine aggregate ok k (amount ok z blank d) (rent ok z blank d) ?_ ?_ _ _ ?_ (fun _ _ => le_rfl)
  · intro p r h
    simp only [amount,rent,if_neg h,le_refl]
  · intro p r
    have h := (frozen z blank p r).adapt d
    have good : (frozen z blank p r).good = ok p := aligned p _
    rw [good] at h
    refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
    · apply sum_congr rfl
      intro T ht
      simp only [amount,frozen,Function.update_self,Function.update_idem,if_pos ht]
    · apply sum_congr rfl
      intro T ht
      simp only [rent,frozen,Function.update_self,Function.update_idem,if_pos ht]
  intro r _
  have nn (p : P) : 0 ≤ amount ok z blank d p r := by
    unfold amount
    split
    · rename_i hp
      have good : (frozen z blank p r).good = ok p := aligned p _
      rw [←good] at hp
      simp only [Config.good,successes,mem_filter,mem_univ,true_and] at hp
      obtain ⟨out,h⟩ := hp
      rw [Config.guess_eq _ _ _ out h]
      exact Action.positive _ _ _ _ _
    exact le_rfl
  unfold loss
  split
  · rename_i h
    obtain ⟨p,hp,fail⟩ := h
    refine le_trans ?_ (single_le_sum (f:=fun p => amount ok z blank d p r) (fun p _ => nn p) (mem_univ p))
    rw [amount,if_pos hp]
    exact fail
  exact sum_nonneg (fun p _ => nn p)
#print axioms atMost
end Adaptive
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
