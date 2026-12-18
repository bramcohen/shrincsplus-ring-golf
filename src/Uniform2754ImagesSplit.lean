import Uniform2754ImagesRegions
import Uniform2754ImagesComplete
namespace Alias29.U2754.Images
open Uniform2754.Calls ShrincsGolf
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000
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
end Alias29.U2754.Images
