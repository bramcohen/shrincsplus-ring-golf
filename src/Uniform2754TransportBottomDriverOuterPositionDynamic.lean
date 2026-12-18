import Uniform2754TransportBottomDriverOuterPositionCover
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
variable {P : Type} [DecidableEq P] [Fintype P] {Q : ℕ}
    (ok : P → Finset Table) (z : P → (P → Table) → Charge Q)
    (blank : Table)
def fixed (p : P) (r : P → Table) := z p (Function.update r p blank)
def localCost (p : P) (r : P → Table) :=
  if r p ∈ ok p then (fixed z blank p r).f (r p) else 0
def localBill (p : P) (r : P → Table) :=
  if r p ∈ ok p then (fixed z blank p r).bill (r p) else 0
def Aligned : Prop := ∀ p r, let d := z p r
  successes d.m d.pos d.key d.policy d.fuel = ok p

theorem simultaneous (k : P → Prop) (aligned : Aligned ok z)
    (event total : (P → Table) → ℚ)
    (cover : ∀ r, vector ok r = k → event r ≤ ∑ p, localCost ok z blank p r)
    (bound : ∀ r, vector ok r = k → (∑ p, localBill ok z blank p r) ≤ total r) :
    (counting (P → Table)).ev (only ok k event) ≤ (counting (P → Table)).ev (only ok k total) := by
  refine aggregate ok k (localCost ok z blank) (localBill ok z blank) ?_ ?_ event total cover bound
  · intro p r h
    simp only [localCost,localBill,if_neg h,le_refl]
  intro p r
  have h := (fixed z blank p r).dynamic
  have good : let d := fixed z blank p r
              successes d.m d.pos d.key d.policy d.fuel = ok p := aligned p _
  dsimp only at good
  rw [good] at h
  refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
  · apply sum_congr rfl
    intro T ht
    simp only [localCost,fixed,Function.update_self,Function.update_idem,if_pos ht]
  · apply sum_congr rfl
    intro T ht
    simp only [localBill,fixed,Function.update_self,Function.update_idem,if_pos ht]
#print axioms simultaneous
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
