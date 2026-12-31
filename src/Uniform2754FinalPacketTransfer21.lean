import Uniform2754FinalPacketAverage21
import Uniform2754ImagesLaw
namespace Alias29.U2754.Images
open Finset Short2755.Windows ShrincsGolf ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000
open scoped ENNReal
open Alias29.Images.FieldTree
theorem fieldCount_pos : 0 < fieldCount := by
 apply Finset.prod_pos
 intro i _
 exact pow_pos (by decide +kernel : 0 < P_F) _
variable (seed : BitVec 128) (D : Finset Query) (cover : ∀ a,request seed a ∈ D)
end
end Alias29.U2754.Images
