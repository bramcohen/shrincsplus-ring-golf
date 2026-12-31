import Uniform2754ImagesLaw
import Uniform2754ImagesSeparate
namespace Alias29.U2754.Images
open Uniform2754.Calls ShrincsGolf
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 600
abbrev Used := {k : Wire.Packet // occupied k}
variable (seed : BitVec 128) (D : Finset Query) (cover : ∀ a,request seed a ∈ D)
 (reads : ∀ k : Used, physicalQuery k.val ∈ D)
end
end Alias29.U2754.Images
