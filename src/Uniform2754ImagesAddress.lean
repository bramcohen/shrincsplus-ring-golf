import Uniform2754ImagesFiber
import Uniform2754ImagesLayout
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree ShrincsGolfCandidate.S2795.Wire ShrincsGolf
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
abbrev Address := (p : Packet) × Fin (grpCalls p.1.val p.2.2.val)
def request (seed : BitVec 128) (a : Address) : Query :=
 wirePrfHt a.1.1.val a.1.2.1.val a.1.2.2.val a.2.val seed
end Alias29.U2754.Images
