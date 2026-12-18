import Uniform2754OrdinaryHistoryProbePickCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

def evaluate (A : Bundle H) (f : Wide.History2754.Plan H → ℚ) :=
  ∑ e ∈ A.choices,e.2*f e.1

def attach (p q : Wide.History2754.Plan H) : Wide.History2754.Plan H :=
  fun i => match p i with
  | some t => some t
  | none => q i

omit [Fintype H] [DecidableEq H] in
theorem evalUnit (f : Wide.History2754.Plan H → ℚ) : evaluate unit f=f (fun _ => none) := by
  simp [evaluate,unit]

omit [DecidableEq H] in
theorem evalJoin (A B : Bundle H) (S T : Finset H) (dis : Disjoint S T)
    (a : safe A S) (b : safe B T) (f : Wide.History2754.Plan H → ℚ) :
    evaluate (join A B) f = evaluate A (fun p => evaluate B (fun q => f (attach p q))) := by
  let P := A.choices ×ˢ B.choices
  have ok : P.filter agree=P := by
    apply filter_true_of_mem
    intro v hv i t h
    obtain ⟨x,y⟩ := mem_product.mp hv
    unfold unionOf
    split
    · rename_i k eq
      exact False.elim (disjoint_left.mp dis (a _ x _ _ eq) (b _ y _ _ h))
    exact h
  change (∑ e ∈ ((P.filter agree).image unionOf).image (pool (P.filter agree)),e.2*f e.1) = _
  rw [ok,Wide.History2754.aggregate]
  unfold P
  rw [sum_product]
  unfold evaluate
  simp only [payOf,mul_sum,mul_assoc]
  rfl

theorem evalPick (S : Finset H) (C : Finset Wide.Ticket) (f : Wide.History2754.Plan H → ℚ) :
    evaluate (pick S C) f = ∑ p ∈ assign S C,f p := by
  rw [evaluate,pick]
  dsimp only
  rw [sum_image]
  · simp
  intro x _ y _ h
  exact congrArg Prod.fst h

#print axioms evalJoin
#print axioms evalPick
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
