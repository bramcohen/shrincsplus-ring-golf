import Uniform2754ImagesAddress
import Uniform2754CallsProducts
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Uniform2754.Calls ShrincsGolf
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 35000
abbrev RawTable := (p : Packet) → Fin (raw p.1.val p.2.2.val)
variable (seed : BitVec 128) (D : Finset Query)
 (cover : ∀ a,request seed a ∈ D)
include cover in
end
end Alias29.U2754.Images
