import Alias29Cycles
import VerificationResidual
namespace Alias29.U2752
open ShrincsGolf OracleComp
def size : Sizes := ⟨2752⟩
theorem compression_limit_iff (blocks : Nat) :
  VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * blocks ≤
   VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * size.signature ↔ blocks ≤ 2257 := by
 change 5024 * blocks ≤ 11340992 ↔ blocks ≤ 2257
 omega
#print axioms compression_limit_iff
end Alias29.U2752
