import Uniform2754ImagesStreamLocal
import Uniform2754ImagesCharges
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4500
variable (b n t : ℕ) (l r : List Node)
def joinRead (fuel : ℕ) :=
  let z := Stream.readPairs (eqr (rsd b)) l r fuel 0 t
  (z.1,z.2.take n)

theorem joinLocal :
    let k := drawsNeeded b t l r
    joinRead b n t (l.take ((k+1)/2)) (r.take (k/2)) (l.length+r.length) =
      (k,(combine b n l r).take t) := by
  dsimp only [joinRead,drawsNeeded]
  rw [Stream.prefixRead _ l r _ _ _ _ _ le_rfl le_rfl,Stream.exactRead,scan_eq]
  simp only [combine,List.take_take,min_comm]
#print axioms joinLocal
end
end Uniform2754.Calls.Wire.Opening
