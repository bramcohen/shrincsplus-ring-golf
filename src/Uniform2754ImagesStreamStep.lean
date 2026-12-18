import Uniform2754ImagesStreamStop
import Uniform2754ImagesStreamJoin
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4500
theorem joinStep (b n t : ℕ) (l r : List Node) :
    let k := drawsNeeded b t l r
    joinRead b n t (l.take ((k+1)/2)) (r.take (k/2)) k =
      (k,(combine b n l r).take t) := by
  let k := drawsNeeded b t l r
  let L := l.take ((k+1)/2)
  let R := r.take (k/2)
  have e := joinLocal b n t l r
  have h : scan (eqr (rsd b)) L R (l.length+r.length) 0 t = k :=
    (Stream.readCount ..).symm.trans (congrArg Prod.fst e)
  have j := Stream.trim (eqr (rsd b)) L R (l.length+r.length) t
  rw [h] at j
  change joinRead b n t L R k = _
  unfold joinRead
  rw [j]
  exact e
#print axioms joinStep
end
end Uniform2754.Calls.Wire.Opening
