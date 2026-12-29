import Uniform2754ImagesFill

/-! Before installation restore the placeholder words at coefficient
sites. The physical assignment on all other sites is retained. -/
namespace Uniform2752.Reader.Refresh
open ShrincsGolf Alias29.U2754.Images Uniform2754.Calls
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 35000

variable (sd : BitVec 128) (D : Finset Query) (sites : ∀ a, request sd a ∈ D)
    (raw : RawTable) (z : ↥D → BitVec 256) (T : Query → BitVec 256)

def restore (i : ↥D) : BitVec 256 :=
  if ∃ a, request sd a = i.val then z i else T i.val

theorem restore_at (a : Address) :
    restore sd D z T (select sd D sites a) = z (select sd D sites a) :=
  if_pos ⟨a,rfl⟩

theorem reinstall (matchesAt : ∀ a, T (request sd a) = scatter raw a) :
    install sd D sites raw (restore sd D z T) = fun i => T i.val := by
  funext i
  by_cases used : ∃ a, request sd a = i.val
  · obtain ⟨a,e⟩ := used
    have same : select sd D sites a = i := Subtype.ext e
    subst i
    exact (Fair.fill_at (select sd D sites) (scatter raw) (restore sd D z T) a).trans
      (matchesAt a).symm
  · rw [untouched sd D sites raw _ i (fun a e => used ⟨a,e⟩)]
    exact if_neg used

end
end Uniform2752.Reader.Refresh
