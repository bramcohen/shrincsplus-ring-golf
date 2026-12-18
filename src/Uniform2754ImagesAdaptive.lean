import Uniform2754ImagesSplit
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
