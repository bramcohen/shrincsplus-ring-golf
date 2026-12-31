import Alias29PinAllMatrix
import Alias29ContactsPairSignedCode
import Alias29PinAllLegs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
set_option maxHeartbeats 6000000
def slots8 (r : Run) : ℕ := 2^(4-(min r.finalBit8 4-min r.first8 4))
def amount4 (b : ℕ) (x : Fin (radix b)) (m : Masks.Mask) (r : Run) :=
 slots8 r * oneCount b (.plain r) (testRank b x m)
def rate4 (b : ℕ) (x : Fin (radix b)) (m : Masks.Mask) (r : Run) :=
 (amount4 b x m r:ℚ)/(16*radix b)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
