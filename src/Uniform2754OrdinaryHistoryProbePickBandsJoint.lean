import Uniform2754OrdinaryHistoryProbePickBandsPlain
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

theorem emptyJoint (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool)
    (V : (H → Choice) → (H → Fin (radix b)) → ℚ) :
    jointSum g u b f ∅ defer V =
      ∑ r ∈ Wide.available u b g,∑ z,let a := Choice.plain ∘ r
        (∏ j, Paired.cost (g j) u b (defer a j) (a j)) * V a z := by
  let F (r : H → Choice) := ∑ z,(∏ j, Paired.cost (g j) u b (defer r j) (r j)) * V r z
  have no (x : ↥(∅ : Mask) × Bool) : False := notMem_empty x.1.val x.1.property
  let a : Paired.Labeling ∅ H := ⟨fun x => (no x).elim,fun {x} {_} _ => (no x).elim⟩
  have one : (univ : Finset (Labeling ∅ H)) = {a} := by
    ext l
    have e : l = a := by ext x;exact (no x).elim
    rw [mem_singleton]
    exact ⟨fun _ => e,fun _ => mem_univ _⟩
  have absent (j : H) : Paired.role a j = none := by
    unfold Paired.role
    exact dif_neg (fun ⟨x,_⟩ => no x)
  unfold jointSum
  rw [one,sum_singleton]
  exact plainSum g u b f (Paired.role a) absent F

#print axioms emptyJoint
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
