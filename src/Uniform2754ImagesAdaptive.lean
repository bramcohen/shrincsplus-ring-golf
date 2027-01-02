import Uniform2754ImagesRegions
import Uniform2754ImagesComplete
namespace Alias29.U2754.Images
open Uniform2754.Calls ShrincsGolf
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 35000
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
section
variable (seed : BitVec 128) (D : Finset Query) (cover : ∀ a,request seed a ∈ D)
    (reads : ∀ k : Used, physicalQuery k.val ∈ D)

abbrev Upper (D : Finset Query) := {q : ↥D // upperDomain q.val}
abbrev Above (D : Finset Query) := Upper D → BitVec 256
def embed : Upper D ↪ ↥D := ⟨Subtype.val,Subtype.val_injective⟩
def early (x : Input D) := (gather (x.1 ∘ select seed D cover),complete D reads x)
def reset (x : Input D) (z : Above D) : Input D :=
  (Fair.fill (embed D) z x.1,x.2)

theorem off (x : Input D) (z : Above D) (i : ↥D) (h : ¬upperDomain i.val) :
    (reset D x z).1 i = x.1 i := by
  have no : ¬ ∃ j,embed D j = i := by
    rintro ⟨j,rfl⟩
    exact h j.property
  simp [reset,Fair.fill,Fair.pick,no]

theorem early_reset (x : Input D) (z : Above D) :
    early seed D cover reads (reset D x z) = early seed D cover reads x := by
  have a : (reset D x z).1 ∘ select seed D cover = x.1 ∘ select seed D cover :=
    funext fun i => off D x z _ (fun h => outside_tree h seed i rfl)
  have b : (reset D x z).1 ∘ useAt D reads = x.1 ∘ useAt D reads :=
    funext fun i => off D x z _ (fun h => outside_search h i.property rfl)
  unfold early complete
  rw [a,b]
  rfl

theorem reset_law : Fair (fun y : Input D × Above D => reset D y.1 y.2) := by
  let swap : Input D × Above D ≃ (Above D × (↥D → BitVec 256)) × Wire.Table :=
    (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm
  exact (Fair.equiv swap).comp ((Fair.extend (V:=BitVec 256) (embed D)).prod
    (g:=@id Wire.Table) (fun _ => rfl))
#print axioms reset_law
#print axioms early_reset
end

variable (seed : BitVec 128) (D : Finset Query) (cover : ∀ a,request seed a ∈ D)
    (reads : ∀ k : Used, physicalQuery k.val ∈ D)

abbrev Early := RawTable × Wire.Table
def above (x : Input D) : Above D := x.1 ∘ embed D

theorem split_law : Fair (fun x : Input D => (early seed D cover reads x,above D x)) := by
  intro F
  let f := fun x : Input D => (early seed D cover reads x,above D x)
  refine Eq.trans (reset_law D (F ∘ f)).symm ?_
  have e : f ∘ (fun y : Input D × Above D => reset D y.1 y.2) =
      Prod.map (early seed D cover reads) (@id (Above D)) := by
    funext y
    exact Prod.ext (early_reset seed D cover reads y.1 y.2)
      (funext fun i => Fair.fill_at (embed D) y.2 y.1.1 i)
  have good : Fair (f ∘ (fun y : Input D × Above D => reset D y.1 y.2)) := by
    rw [e]
    exact (full_law seed D cover reads).prod (g:=@id (Above D)) (fun _ => rfl)
  exact good F

theorem adaptive_law {A : Type} [Fintype A] (selectTape : Early → Above D → A)
    (law : ∀ e, Fair (selectTape e)) :
    Fair (fun x : Input D =>
      (early seed D cover reads x,selectTape (early seed D cover reads x) (above D x))) :=
  (split_law seed D cover reads).comp (Fair.pair (f:=@id Early) (g:=selectTape)
    (fun _ => rfl) law)

#print axioms adaptive_law
end
end Alias29.U2754.Images
