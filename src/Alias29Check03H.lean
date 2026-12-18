import Alias29LiteralBridge
import Alias29Small16x3
import Alias29Small32x3
import Alias29Small64x3
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell03w16 : LiteralProof 0 2 := by
  constructor
  · change baseFits 16 3
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small16x3
#print axioms cell03w16
theorem cell03w32 : LiteralProof 1 2 := by
  constructor
  · change baseFits 32 3
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small32x3
#print axioms cell03w32
theorem cell03w64 : LiteralProof 2 2 := by
  constructor
  · change baseFits 64 3
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small64x3
#print axioms cell03w64
theorem load03 (k : Fin 3) : LiteralProof k 2 := by
  fin_cases k
  · exact cell03w16
  · exact cell03w32
  · exact cell03w64
#print axioms load03
end Short2755.Primary.RootGame.Alias29.Reentry
