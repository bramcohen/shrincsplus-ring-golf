import Uniform2754ImagesLaw
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Uniform2754.Calls ShrincsGolf
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000

def scatter := (Equiv.ofBijective gather gather_bij).symm
variable (seed : BitVec 128) (D : Finset Query) (cover : ∀ a,request seed a ∈ D)

def install (r : RawTable) (z : ↥D → BitVec 256) :=
  Fair.fill (select seed D cover) (scatter r) z

theorem install_law :
    Fair (fun p : RawTable × (↥D → BitVec 256) => install seed D cover p.1 p.2) :=
  Fair.column (select seed D cover) (Fair.equiv scatter)

theorem read_installed (r : RawTable) (z : ↥D → BitVec 256) :
    gather (install seed D cover r z ∘ select seed D cover) = r := by
  have e : install seed D cover r z ∘ select seed D cover = scatter r :=
    funext fun i => Fair.fill_at _ _ _ i
  rw [e]
  exact (Equiv.ofBijective gather gather_bij).apply_symm_apply r

theorem untouched (r : RawTable) (z : ↥D → BitVec 256) (i : ↥D)
    (h : ∀ a,request seed a ≠ i.val) : install seed D cover r z i = z i := by
  have no : ¬ ∃ a,select seed D cover a = i := by
    rintro ⟨a,e⟩
    exact h a (congrArg Subtype.val e)
  simp [install,Fair.fill,Fair.pick,no]
#print axioms install_law
#print axioms read_installed
#print axioms untouched
end
end Alias29.U2754.Images
