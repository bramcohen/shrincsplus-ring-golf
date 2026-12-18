import Alias29LiteralBridge
import Alias29Small16x4
import Alias29Small32x4
import Alias29Small64x4
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell04w16 : LiteralProof 0 3 := by
  constructor
  · change baseFits 16 4
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small16x4
#print axioms cell04w16
theorem cell04w32 : LiteralProof 1 3 := by
  constructor
  · change baseFits 32 4
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small32x4
#print axioms cell04w32
theorem cell04w64 : LiteralProof 2 3 := by
  constructor
  · change baseFits 64 4
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small64x4
#print axioms cell04w64
theorem load04 (k : Fin 3) : LiteralProof k 3 := by
  fin_cases k
  · exact cell04w16
  · exact cell04w32
  · exact cell04w64
#print axioms load04
end Short2755.Primary.RootGame.Alias29.Reentry
