import Uniform2754OrdinaryHistoryProbePickFine
import Uniform2754OrdinaryHistoryProbeOwnerSplitSum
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

variable {S T : Finset H}
def nextSide (S T : Finset H) : ((↥S) ⊕ ↥(T \ S)) ↪ H :=
  ⟨Sum.elim Subtype.val Subtype.val,by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact ((mem_sdiff.mp j.property).2 ((show i.val=j.val from h) ▸ i.property)).elim
    · exact ((mem_sdiff.mp i.property).2 ((show j.val=i.val from h.symm) ▸ j.property)).elim
    exact congrArg Sum.inr (Subtype.ext h)⟩

theorem sideRange (h : S ⊆ T) (i : H) : i ∈ T ↔ ∃ y,nextSide S T y=i := by
  constructor
  · intro a
    by_cases b : i ∈ S
    · exact ⟨.inl ⟨i,b⟩,rfl⟩
    exact ⟨.inr ⟨i,mem_sdiff.mpr ⟨a,b⟩⟩,rfl⟩
  rintro ⟨s,rfl⟩
  cases s with
  | inl i => exact h i.property
  | inr i => exact (mem_sdiff.mp i.property).1

omit [DecidableEq D] in
theorem changeLabels {Y : Type} [Fintype Y] [DecidableEq Y]
    (u : Y ↪ H) (h : ∀ i,i ∈ S ↔ ∃ y,u y=i) (f : (D ↪ H) → ℚ) :
    (∑ v ∈ available D S,f v) = ∑ x : D ↪ Y,f (x.trans u) := by
  symm
  refine sum_bij (fun x _ => x.trans u) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi
    obtain ⟨d,_,rfl⟩ := mem_image.mp hi
    exact (h _).mpr ⟨x d,rfl⟩
  · intro x _ y _ eq
    exact Function.Embedding.ext fun i => u.injective
      (congrArg (fun v : D ↪ H => v i) eq)
  intro v hv
  have e (d) := (h _).mp ((mem_filter.mp hv).2 (mem_image_of_mem v (mem_univ d)))
  choose y hy using e
  exact ⟨⟨y,fun i j eq => v.injective ((hy i).symm.trans ((congrArg u eq).trans (hy j)))⟩,
    mem_univ _,Function.Embedding.ext hy⟩

#print axioms changeLabels
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
