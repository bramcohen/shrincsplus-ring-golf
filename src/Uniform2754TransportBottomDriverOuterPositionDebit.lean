import Uniform2754TransportBottomDriverOuterPosition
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
def vector (r : P → A) : P → Prop := fun p => r p ∈ ok p
def only (k : P → Prop) (f : (P → A) → ℚ) (r : P → A) :=
  if vector ok r = k then f r else 0
theorem step (p : P) (r : P → A) (t : A) (h : t ∈ ok p) :
    vector ok (Function.update r p t) = Function.update (vector ok r) p True := by
  funext i
  by_cases z : i = p
  · subst i; simp [vector,h]
  simp [vector,z]
theorem debit (k : P → Prop) (p : P) (cost bill : (P → A) → ℚ)
    (idle : ∀ r, r p ∉ ok p → cost r ≤ bill r)
    (active : ∀ r, (∑ t ∈ ok p, cost (Function.update r p t)) ≤
      ∑ t ∈ ok p, bill (Function.update r p t)) :
    (counting (P → A)).ev (only ok k cost) ≤ (counting (P → A)).ev (only ok k bill) := by
  rw [refresh_row p,refresh_row p (only ok k bill)]
  apply RootGame.mono
  intro r
  rw [counting_ev,counting_ev]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [←sum_add_sum_compl (ok p),←sum_add_sum_compl (ok p) (fun t => only ok k bill (Function.update r p t))]
  apply add_le_add
  · have spec (f : (P → A) → ℚ) :
        (∑ t ∈ ok p, only ok k f (Function.update r p t)) =
          if Function.update (vector ok r) p True = k then ∑ t ∈ ok p, f (Function.update r p t) else 0 := by
      by_cases h : Function.update (vector ok r) p True = k
      · rw [if_pos h]
        apply sum_congr rfl
        intro t ht
        simp only [only,step ok p r t ht,if_pos h]
      · rw [if_neg h]
        apply sum_eq_zero
        intro t ht
        simp only [only,step ok p r t ht,if_neg h]
    rw [spec,spec]
    split
    · exact active r
    exact le_rfl
  · apply sum_le_sum
    intro t ht
    unfold only
    split
    · apply idle; simpa using (mem_compl.mp ht)
    exact le_rfl
#print axioms debit
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
