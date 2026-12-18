import Uniform2754TransportBottomDriverOuterServiceUnion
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
namespace Services
variable (mask : Table → Table → Mask) (f side main : Table → ℚ) (Q : ℕ)
structure Witness (S : Finset Table) where
  sz : Sizes
  c : Common sz
  ss : Place → Spec sz
  b : Table
  sk : SecretKey
  oracle : Table → Hash
  fee : Table → Tape (Q-2) → ℚ
  tag : Table → Tape (Q-2) → Prop
  events : SignalEvents c ss Q sk oracle S f fee tag
  expenses : ∀ T ∈ S, feeMean Q fee T ≤ side T
  payment : ∀ T ∈ S, (fair (Q-2)).ev (fun t => bill c ss Q T t tag b) ≤ main T
def Witnessed :=
  ∀ R k, let S := chunk mask R k
    (∀ T ∈ S, f T - side T - main T ≤ 0) ∨
    ∃ w : Witness f side main Q S, accepted R w.c w.ss k = S
theorem expenseSum {X : Type} (S : Finset X) (f side main g h : X → ℚ)
    (a : ∀ T ∈ S, g T ≤ side T) (b : ∀ T ∈ S, h T ≤ main T)
    (t : (∑ T ∈ S, (f T - g T)) ≤ ∑ T ∈ S, h T) :
    (∑ T ∈ S, (f T - side T - main T)) ≤ 0 := by
  rw [sum_sub_distrib,sub_nonpos]
  exact (sum_le_sum (fun T hT => sub_le_sub_left (a T hT) (f T))).trans
    (t.trans (sum_le_sum b))
theorem individual (S : Finset Table) (w : Witness f side main Q S) (R : Table) (k : Mask)
    (eq : accepted R w.c w.ss k = S) :
    (∑ T ∈ S, (f T - side T - main T)) ≤ 0 := by
  rcases w with ⟨sz,c,ss,b,sk,oracle,fee,tag,a,expenses,payment⟩
  change accepted R c ss k = S at eq
  subst S
  have t := all_paid c ss Q sk oracle f fee tag b R k a
  exact expenseSum _ f side main (feeMean Q fee) (fun T => (fair (Q-2)).ev (fun t => bill c ss Q T t tag b)) expenses payment t
theorem priced (ok : Witnessed mask f side main Q) :
    (counting Table).ev f ≤ (counting Table).ev main + (counting Table).ev side := by
  have h : (counting Table).ev (fun T => f T - side T - main T) ≤ 0 := by
    apply total mask
    intro R k S
    rw [mul_zero]
    rcases ok R k with h | ⟨w,e⟩
    · exact sum_nonpos h
    exact individual f side main Q S w R k e
  rw [RootGame.sub,RootGame.sub,sub_nonpos,sub_le_iff_le_add] at h
  exact h
#print axioms priced
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
