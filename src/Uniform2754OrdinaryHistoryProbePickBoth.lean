import Uniform2754OrdinaryHistoryProbePickPair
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

theorem splitWords (A : D → Finset Wide.Ticket) (B : E → Finset Wide.Ticket)
    (f : (D ⊕ E → Wide.Ticket) → ℚ) :
    (∑ z ∈ Fintype.piFinset (Sum.elim A B),f z) =
      ∑ x ∈ Fintype.piFinset A,∑ y ∈ Fintype.piFinset B,f (Sum.elim x y) := by
  have eq : (∑ q ∈ Fintype.piFinset A ×ˢ Fintype.piFinset B,
      f (Sum.elim q.1 q.2)) =
      ∑ x ∈ Fintype.piFinset A,∑ y ∈ Fintype.piFinset B,f (Sum.elim x y) := sum_product _ _ _
  rw [←eq]
  symm
  refine sum_bij (fun q _ => Sum.elim q.1 q.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q h
    obtain ⟨x,y⟩ := mem_product.mp h
    apply Fintype.mem_piFinset.mpr
    rintro (i|j)
    · exact Fintype.mem_piFinset.mp x i
    exact Fintype.mem_piFinset.mp y j
  · intro x _ y _ e
    exact Prod.ext (funext fun i => congrFun e (.inl i)) (funext fun j => congrFun e (.inr j))
  intro z h
  refine ⟨(fun i => z (.inl i),fun j => z (.inr j)),mem_product.mpr
    ⟨Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp h (.inl i)),
      Fintype.mem_piFinset.mpr (fun j => Fintype.mem_piFinset.mp h (.inr j))⟩,?_⟩
  funext i
  cases i <;> rfl

omit [Fintype H] [DecidableEq D] [DecidableEq E] in
theorem writeBoth (v : (D ⊕ E) ↪ H) (x : D → Wide.Ticket) (y : E → Wide.Ticket) :
    writeAt v (Sum.elim x y) =
      attach (writeAt (separate v).1 x) (writeAt (separate v).2 y) := by
  funext i
  by_cases h : i ∈ univ.image v
  · obtain ⟨a,_,rfl⟩ := mem_image.mp h
    rw [own]
    unfold attach
    cases a with
    | inl a =>
      have e : writeAt (separate v).1 x (v (.inl a))=some (x a) := own _ _ a
      rw [e];rfl
    | inr a =>
      have e : writeAt (separate v).2 y (v (.inr a))=some (y a) := own _ _ a
      have ne : v (.inr a) ∉ univ.image (separate v).1 := by
        intro k
        obtain ⟨d,_,eq⟩ := mem_image.mp k
        exact Sum.inl_ne_inr (v.injective (show v (.inl d)=v (.inr a) from eq))
      rw [remote _ _ _ ne,e];rfl
  have non (α : Type) [Fintype α] (f : α ↪ H) (k : ∀ j,∃ d,f j=v d) : i ∉ univ.image f := by
    intro l
    obtain ⟨j,_,rfl⟩ := mem_image.mp l
    obtain ⟨d,e⟩ := k j
    exact h (mem_image.mpr ⟨d,mem_univ _,e.symm⟩)
  rw [remote _ _ _ h,attach,remote _ _ _ (non D (separate v).1 (fun j => ⟨.inl j,rfl⟩)),
    remote _ _ _ (non E (separate v).2 (fun j => ⟨.inr j,rfl⟩))]

#print axioms writeBoth
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
