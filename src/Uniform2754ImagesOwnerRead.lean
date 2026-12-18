import Uniform2754ImagesOwnerTrace
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (merkleNodeOf)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500
set_option exponentiation.threshold 600
variable (h g : Table) (w : Width) (p : Position) (o : Fin 64) (x : Base × Base)
def readOwner (t : ℕ) :=
  leafTrace h w p o x t ++ ownerKeys h w p o x t

theorem readOwnerLength (t : ℕ) :
    (readOwner h w p o x t).length = under w t + min t (rootCount w) := by
  rw [readOwner,List.length_append,leafTraceLen]
  simp only [ownerKeys,List.length_map,List.length_take,List.length_finRange]

theorem readOwnerAgrees (t : ℕ) (e : ∀ k ∈ readOwner h w p o x t,h k = g k) :
    (labels (actualRoot h w p o x)).take t = (labels (actualRoot g w p o x)).take t := by
  have s := ownerStable h g w p o x t (fun k hk => e k (List.mem_append_left _ hk))
  rw [←ownerExact,←ownerExact,←s]
  apply List.map_congr_left
  intro i hi
  exact congrArg merkleNodeOf (e i (List.mem_append_right _ hi))
#print axioms readOwnerLength
#print axioms readOwnerAgrees
end
end Uniform2754.Calls.Wire.Opening
