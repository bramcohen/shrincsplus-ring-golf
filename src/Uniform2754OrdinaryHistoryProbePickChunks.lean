import Uniform2754OrdinaryHistoryProbePickStages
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

variable (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (S : Finset H) (f : Gain H) (A : Finset Wide.Ticket)

theorem drawTerms :
    stages J C rule n h k (fun d => actual S f (prepend (role Unit A) d)) =
      ∑ i ∈ S,∑ t ∈ A,stages J C rule n h k
        (actual (S.erase i) (fun q => f (attach (onePlan i t) q))) := by
  have e (d : Chart) : actual S f (prepend (role Unit A) d) =
      ∑ i ∈ S,∑ t ∈ A,actual (S.erase i) (fun q => f (attach (onePlan i t) q)) d :=
    firstRole A d.menu S f
  simp_rw [e]
  rw [linearStages]
  apply sum_congr rfl
  intro i _
  rw [linearStages]

theorem splitTerms (m : ℕ) :
    stages J C rule n h k (fun d => actual S f (prepend (role (Fin m) A) d)) =
      ∑ v : Fin m ↪ H,if univ.image v ⊆ S then
        ∑ z ∈ Fintype.piFinset (fun _ : Fin m => A),
          stages J C rule n h k (actual (S \ univ.image v) (fun q => f (attach (writeAt v z) q)))
        else 0 := by
  have e (d : Chart) : actual S f (prepend (role (Fin m) A) d) =
      ∑ v ∈ available (Fin m) S,∑ z ∈ Fintype.piFinset (fun _ : Fin m => A),
        actual (S \ univ.image v) (fun q => f (attach (writeAt v z) q)) d :=
    joinRoles _ d.menu S f
  simp_rw [e]
  rw [linearStages,←sum_filter]
  apply sum_congr rfl
  intro i _
  rw [linearStages]

theorem splitEnd (m : ℕ) :
    actual S f (role (Fin m) A) =
      ∑ v : Fin m ↪ H,if univ.image v ⊆ S then
        ∑ z ∈ Fintype.piFinset (fun _ : Fin m => A), f (writeAt v z)
        else 0 := by
  rw [←sum_filter]
  rfl

theorem nothing : actual S f vacant = f (fun _ => none) := noRoles _ _ _

#print axioms drawTerms
#print axioms splitTerms
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
