import Alias29LiteralBridge
import Alias29Small16x2
import Alias29Small32x2
import Alias29Small64x2
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell02w16 : LiteralProof 0 1 := by
  constructor
  · change baseFits 16 2
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small16x2
#print axioms cell02w16
theorem cell02w32 : LiteralProof 1 1 := by
  constructor
  · change baseFits 32 2
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small32x2
#print axioms cell02w32
theorem cell02w64 : LiteralProof 2 1 := by
  constructor
  · change baseFits 64 2
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small64x2
#print axioms cell02w64
theorem load02 (k : Fin 3) : LiteralProof k 1 := by
  fin_cases k
  · exact cell02w16
  · exact cell02w32
  · exact cell02w64
#print axioms load02
end Short2755.Primary.RootGame.Alias29.Reentry
