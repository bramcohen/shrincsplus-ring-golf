import Uniform2754OrdinaryHistoryProbePickDraw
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

variable {D : Type} [Fintype D]

def writeAt (v : D ↪ H) (z : D → Wide.Ticket) : Wide.History2754.Plan H :=
  Function.extend v (some ∘ z) (fun _ => none)

omit [Fintype H] [Fintype D] [DecidableEq H] in
theorem own (v : D ↪ H) (z : D → Wide.Ticket) (i : D) :
    writeAt v z (v i)=some (z i) := v.injective.extend_apply _ _ _

omit [Fintype H] in
theorem remote (v : D ↪ H) (z : D → Wide.Ticket) (x : H) (h : x ∉ univ.image v) :
    writeAt v z x=none := by
  unfold writeAt
  exact Function.extend_apply' _ _ _ (by simpa using h)

theorem assignSum [DecidableEq D] (C : Finset Wide.Ticket) (f : Wide.History2754.Plan H → ℚ) (v : D ↪ H) :
    (∑ p ∈ assign (univ.image v) C,f p) =
      ∑ z ∈ Fintype.piFinset (fun _ : D => C),f (writeAt v z) := by
  symm
  refine sum_bij (fun z _ => writeAt v z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    apply Fintype.mem_piFinset.mpr
    intro x
    split
    · rename_i h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [own]
      exact mem_image_of_mem _ (Fintype.mem_piFinset.mp hz i)
    rename_i h
    rw [remote v z x h]
    exact mem_singleton_self _
  · intro z _ y _ he
    funext i
    have e := congrFun he (v i)
    rw [own,own] at e
    exact Option.some.inj e
  intro p hp
  have h (i : D) : ∃ t ∈ C,some t=p (v i) := by
    have a := Fintype.mem_piFinset.mp hp (v i)
    rw [if_pos (mem_image_of_mem _ (mem_univ _))] at a
    exact mem_image.mp a
  choose z hz eq using h
  refine ⟨z,Fintype.mem_piFinset.mpr hz,?_⟩
  funext x
  by_cases b : x ∈ univ.image v
  · obtain ⟨i,_,rfl⟩ := mem_image.mp b
    exact (own _ _ _).trans (eq i)
  rw [remote _ _ x b]
  have a := Fintype.mem_piFinset.mp hp x
  symm
  simpa only [if_neg b,mem_singleton] using a

#print axioms assignSum
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
