import Uniform2754OrdinaryHistoryProbePickRoles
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

variable {D : Type} [Fintype D] [DecidableEq D]
def pin (i : H) : Unit ↪ H := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩

theorem rangePin (i : H) : univ.image (pin i)={i} := by
  ext j
  rw [mem_image,mem_singleton]
  exact ⟨fun ⟨_,_,h⟩ => h.symm,fun h => ⟨(),mem_univ _,h.symm⟩⟩

theorem pinSum (S : Finset H) (f : (Unit ↪ H) → ℚ) :
    (∑ v ∈ available Unit S,f v) = ∑ i ∈ S,f (pin i) := by
  symm
  refine sum_bij (fun i _ => pin i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by rw [rangePin];exact singleton_subset_iff.mpr hi⟩
  · intro i _ j _ eq
    exact congrArg (fun v : Unit ↪ H => v ()) eq
  intro v hv
  exact ⟨v (),(mem_filter.mp hv).2 (mem_image_of_mem _ (mem_univ ())),
    Function.Embedding.ext (fun x => by cases x;rfl)⟩

theorem firstRole (A : Finset Wide.Ticket) (B : D → Finset Wide.Ticket)
    (S : Finset H) (f : Gain H) :
    roleSum (Sum.elim (fun _ : Unit => A) B) S f =
      ∑ i ∈ S,∑ t ∈ A, roleSum B (S.erase i) (fun q => f (attach (onePlan i t) q)) := by
  rw [joinRoles,pinSum]
  apply sum_congr rfl
  intro i _
  have h := assignSum A (fun p => roleSum B (S.erase i) (fun q => f (attach p q))) (pin i)
  rw [rangePin,oneAt] at h
  rw [rangePin,sdiff_singleton_eq_erase]
  exact h.symm

#print axioms firstRole
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
