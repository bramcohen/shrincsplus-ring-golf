import Uniform2754ImagesSeparate
import Alias29ColumnFamilyAddresses
import Uniform2754ImagesJoint
import Uniform2754CallsPackets
namespace Alias29.U2754.Images
open Uniform2754.Calls ShrincsGolf
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000
variable (seed : BitVec 128) (D : Finset Query) (cover : ∀ a,request seed a ∈ D)
 (reads : ∀ k : Used, physicalQuery k.val ∈ D)
abbrev Early := RawTable × Wire.Table
end
end Alias29.U2754.Images
