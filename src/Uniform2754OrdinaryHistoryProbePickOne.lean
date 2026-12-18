import Uniform2754OrdinaryHistoryProbePickWords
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

def onePlan (j : H) (t : Wide.Ticket) : Wide.History2754.Plan H :=
  fun i => if i=j then some t else none

theorem oneAt (j : H) (C : Finset Wide.Ticket) (f : Wide.History2754.Plan H → ℚ) :
    (∑ p ∈ assign {j} C,f p) = ∑ t ∈ C,f (onePlan j t) := by
  symm
  refine sum_bij (fun t _ => onePlan j t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases e : i=j
    · subst i
      simp [onePlan,ht]
    simp [onePlan,e]
  · intro x _ y _ e
    simpa [onePlan] using congrFun e j
  intro p hp
  have m := Fintype.mem_piFinset.mp hp j
  simp only [mem_singleton,if_true] at m
  obtain ⟨t,ht,eq⟩ := mem_image.mp m
  refine ⟨t,ht,?_⟩
  funext i
  by_cases e : i=j
  · subst i;simpa [onePlan] using eq
  have a := Fintype.mem_piFinset.mp hp i
  simp [e] at a
  simp [onePlan,e,a]

#print axioms oneAt
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
