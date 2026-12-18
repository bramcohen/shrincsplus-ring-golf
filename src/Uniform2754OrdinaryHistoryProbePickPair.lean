import Uniform2754OrdinaryHistoryProbePickPolicy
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

def available (D : Type) [Fintype D] (S : Finset H) :=
  (univ : Finset (D ↪ H)).filter (fun p : D ↪ H => univ.image p ⊆ S)

def separate (v : (D ⊕ E) ↪ H) : Σ _ : D ↪ H,E ↪ H :=
  ⟨⟨fun i => v (.inl i),fun _ _ e => Sum.inl.inj (v.injective e)⟩,
   ⟨fun i => v (.inr i),fun _ _ e => Sum.inr.inj (v.injective e)⟩⟩

omit [Fintype H] [DecidableEq H] [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
theorem separateInj : Function.Injective (separate (D:=D) (E:=E) (H:=H)) := by
  intro x y h
  apply Function.Embedding.ext
  rintro (i|j)
  · exact congrArg (fun z => z.1 i) h
  exact congrArg (fun z => z.2 j) h

omit [DecidableEq D] [DecidableEq E] in
theorem slices (S : Finset H) :
    (available (D ⊕ E) S).image separate =
      (available D S).sigma fun v => available E (S \ univ.image v) := by
  ext z
  rw [mem_image,mem_sigma]
  constructor
  · rintro ⟨v,h,rfl⟩
    have s := (mem_filter.mp h).2
    constructor
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact s (mem_image_of_mem v (mem_univ (Sum.inl i : D ⊕ E)))
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨s (mem_image_of_mem v (mem_univ (Sum.inr j : D ⊕ E))),?_⟩
    intro a
    obtain ⟨i,_,e⟩ := mem_image.mp a
    exact Sum.inl_ne_inr (v.injective (show v (.inl i)=v (.inr j) from e))
  rintro ⟨hx,hy⟩
  have a := (mem_filter.mp hx).2
  have b := (mem_filter.mp hy).2
  have ne (i : D) (j : E) : z.1 i ≠ z.2 j :=
    fun e => (mem_sdiff.mp (b (mem_image_of_mem _ (mem_univ j)))).2
      (mem_image.mpr ⟨i,mem_univ _,e⟩)
  let v : (D ⊕ E) ↪ H := ⟨Sum.elim z.1 z.2,by
    rintro (i|i) (j|j) k
    · exact congrArg Sum.inl (z.1.injective k)
    · exact (ne i j k).elim
    · exact (ne j i k.symm).elim
    exact congrArg Sum.inr (z.2.injective k)⟩
  refine ⟨v,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  cases i with
  | inl i => exact a (mem_image_of_mem _ (mem_univ i))
  | inr j => exact (mem_sdiff.mp (b (mem_image_of_mem _ (mem_univ j)))).1

#print axioms slices
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
