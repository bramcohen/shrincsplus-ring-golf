import Uniform2754OrdinaryHistoryProbePickAuction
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

open Wide.History2754.Witness
variable {X : Type} [DecidableEq X]

theorem shelf (p : X → Path) (w : Path) (L : H → Finset X)
    (P : Finset (H → X)) (sub : P ⊆ Fintype.piFinset L)
    (E G : Finset (Wide.History2754.Plan H × ℚ))
    (low : ∀ e ∈ E,0 ≤ e.2) (late : ∀ g ∈ G,0 ≤ g.2)
    (W : (H → X) → ℚ) (zero : ∀ x,0 ≤ W x) :
    (∑ x ∈ P,(∑ e ∈ E,if Witness.kept (p ∘ x) w 28 e.1 then e.2 else 0) *
       ((∑ g ∈ G,if Witness.kept (p ∘ x) w 32 g.1 then g.2 else 0) * W x)) ≤
    ∑ e ∈ E,e.2 * ∑ g ∈ G,g.2 * ∑ x ∈ Fintype.piFinset (Wide.pairBox p L w (e.1,g.1)),W x := by
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  rw [sum_comm]
  apply sum_le_sum
  intro g hg
  let test := fun x : H → X => Witness.kept (p ∘ x) w 28 e.1 ∧ Witness.kept (p ∘ x) w 32 g.1
  trans ∑ x ∈ P.filter test,e.2*(g.2*W x)
  · rw [sum_filter]
    apply sum_le_sum
    intro x _
    by_cases a : Witness.kept (p ∘ x) w 28 e.1 <;>
      by_cases b : Witness.kept (p ∘ x) w 32 g.1 <;> simp [test,a,b]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => mul_nonneg (low e he)
    (mul_nonneg (late g hg) (zero x)))
  intro x hx
  obtain ⟨h,a,b⟩ := mem_filter.mp hx
  exact Fintype.mem_piFinset.mpr (fun j => mem_filter.mpr
    ⟨Fintype.mem_piFinset.mp (sub h) j,a j,b j⟩)

#print axioms shelf
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
