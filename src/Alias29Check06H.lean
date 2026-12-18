import Alias29LiteralBridge
import Alias29Small16x6
import Alias29Small32x6
import Alias29Small64x6
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell06w16 : LiteralProof 0 5 := by
  constructor
  · change baseFits 16 6
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small16x6
#print axioms cell06w16
theorem cell06w32 : LiteralProof 1 5 := by
  constructor
  · change baseFits 32 6
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small32x6
#print axioms cell06w32
theorem cell06w64 : LiteralProof 2 5 := by
  constructor
  · change baseFits 64 6
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small64x6
#print axioms cell06w64
theorem load06 (k : Fin 3) : LiteralProof k 5 := by
  fin_cases k
  · exact cell06w16
  · exact cell06w32
  · exact cell06w64
#print axioms load06
end Short2755.Primary.RootGame.Alias29.Reentry
