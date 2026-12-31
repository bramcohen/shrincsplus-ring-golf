import Uniform2754ImagesAddress
import Uniform2754CallsCell
namespace Alias29.U2754.Images
open Uniform2754.Calls ShrincsGolf ShrincsGolfCandidate.S2795.Wire
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 600
def physicalQuery (k : Wire.Packet) : Query := ⟨0,BitVec.ofFin k⟩
def occupied (k : Wire.Packet) :=
 (∃ p o, Wire.ownerRegion p o k) ∨ (∃ p c, Wire.upperAt p c (Wire.physical k))
end Alias29.U2754.Images
