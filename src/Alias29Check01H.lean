import Alias29LiteralBridge
import Alias29Small16x1
import Alias29Small32x1
import Alias29Small64x1
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell01w16 : LiteralProof 0 0 := by
  constructor
  · change baseFits 16 1
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small16x1
#print axioms cell01w16
theorem cell01w32 : LiteralProof 1 0 := by
  constructor
  · change baseFits 32 1
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small32x1
#print axioms cell01w32
theorem cell01w64 : LiteralProof 2 0 := by
  constructor
  · change baseFits 64 1
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small64x1
#print axioms cell01w64
theorem load01 (k : Fin 3) : LiteralProof k 0 := by
  fin_cases k
  · exact cell01w16
  · exact cell01w32
  · exact cell01w64
#print axioms load01
end Short2755.Primary.RootGame.Alias29.Reentry
