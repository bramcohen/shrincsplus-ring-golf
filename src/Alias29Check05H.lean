import Alias29LiteralBridge
import Alias29Small16x5
import Alias29Small32x5
import Alias29Small64x5
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell05w16 : LiteralProof 0 4 := by
  constructor
  · change baseFits 16 5
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small16x5
theorem cell05w32 : LiteralProof 1 4 := by
  constructor
  · change baseFits 32 5
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small32x5
theorem cell05w64 : LiteralProof 2 4 := by
  constructor
  · change baseFits 64 5
    unfold baseFits
    intro i h k; omega
  · exact Integer.Small64x5
theorem load05 (k : Fin 3) : LiteralProof k 4 := by
  fin_cases k
  · exact cell05w16
  · exact cell05w32
  · exact cell05w64
end Short2755.Primary.RootGame.Alias29.Reentry
