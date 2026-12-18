import Uniform2754ImagesRegionEq
import Uniform2754ImagesCharges
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option exponentiation.threshold 600
variable (h g : Table) (w : Width) (p : Place)
theorem sameOwner (o : Fin 64) (x : Base × Base) (k : Fin (rootCount w))
    (e : ∀ i, ownerRegion (widen p) o i → h i = g i) :
    actualRoot h w (widen p) o x k = actualRoot g w (widen p) o x k := by
  have q (b : Bool) : rebuild h (sideSite h w (widen p) o x k b) =
      rebuild g (sideSite g w (widen p) o x k b) := by
    apply sameHalf
    intro i hi
    apply e
    left
    cases b
    · left;exact hi
    · right;exact hi
  rw [actualRoot,actualRoot,q false,q true]
  exact e _ (.inr ⟨⟨widen p,o,_,_⟩,rfl,rfl,rfl⟩)

theorem sameChannel (c : Channel) (e : ∀ i,upperAt p c (physical i) → h i = g i) :
    readUpper p h c = readUpper p g c := by
  funext y
  exact e _ ⟨y,rfl⟩
#print axioms sameOwner
#print axioms sameChannel
end
end Uniform2754.Calls.Wire.Opening
