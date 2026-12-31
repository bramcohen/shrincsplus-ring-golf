import Uniform2754ImagesFiber
import Uniform2754ImagesLayout
import Uniform2754ImagesLaw
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
def unpackCoefficients (r : RawTable) (i : Packet) :=
 coefsOf (grpCoefs i.1.val i.2.2.val) (r i).val
def fieldCount : ℕ := ∏ i : Packet, modulus i.1.val i.2.2.val
end
end Alias29.U2754.Images
