import Uniform2754OrdinaryHistoryProbePickBoth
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

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

abbrev Gain (H : Type) := Wide.History2754.Plan H → ℚ

def roleSum (A : D → Finset Wide.Ticket) (S : Finset H) (f : Gain H) :=
  ∑ v ∈ available D S,∑ z ∈ Fintype.piFinset A,f (writeAt v z)

theorem joinRoles (A : D → Finset Wide.Ticket) (B : E → Finset Wide.Ticket)
    (S : Finset H) (f : Gain H) :
    roleSum (Sum.elim A B) S f =
      ∑ v ∈ available D S,∑ x ∈ Fintype.piFinset A,
        roleSum B (S \ univ.image v) (fun q => f (attach (writeAt v x) q)) := by
  let F := fun t : (Σ _ : D ↪ H,E ↪ H) =>
    ∑ x ∈ Fintype.piFinset A,∑ y ∈ Fintype.piFinset B,f (attach (writeAt t.1 x) (writeAt t.2 y))
  calc
    _ = ∑ v ∈ available (D ⊕ E) S,F (separate v) := by
      unfold roleSum
      apply sum_congr rfl
      intro v _
      rw [splitWords]
      simp only [writeBoth,F]
    _ = ∑ t ∈ (available (D ⊕ E) S).image separate,F t := by rw [sum_image separateInj.injOn]
    _ = _ := by
      rw [slices,sum_sigma]
      apply sum_congr rfl
      intro v _
      unfold F roleSum
      rw [sum_comm]

theorem noRoles (A : Empty → Finset Wide.Ticket) (S : Finset H) (f : Gain H) :
    roleSum A S f=f (fun _ => none) := by
  have av : available Empty S = univ := by
    apply eq_univ_of_forall
    intro z
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i h
    obtain ⟨k,_⟩ := mem_image.mp h
    exact nomatch k
  have narrow : Fintype.piFinset A = {Empty.elim} := by
    ext x
    rw [Fintype.mem_piFinset,mem_singleton]
    exact ⟨fun _ => funext fun i => (nomatch i),fun _ i => nomatch i⟩
  have bare (v : Empty ↪ H) : writeAt v Empty.elim=(fun _ => none) := by
    funext i
    exact remote _ _ _ (by intro h;obtain ⟨k,_⟩ := mem_image.mp h; exact nomatch k)
  rw [roleSum,av,narrow]
  simp only [sum_singleton,bare,sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_empty,
    Nat.descFactorial_zero,one_smul]

#print axioms joinRoles
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
