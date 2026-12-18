import Alias29LiteralBridge
import Alias29Check11G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell11w16 : LiteralProof 0 10 := by
  constructor
  · change baseFits 16 11
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check11.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check11.result
#print axioms cell11w16
theorem cell11w32 : LiteralProof 1 10 := by
  constructor
  · change baseFits 32 11
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check11.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check11.W32.result
#print axioms cell11w32
theorem cell11w64 : LiteralProof 2 10 := by
  constructor
  · change baseFits 64 11
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check11.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check11.W64.result
#print axioms cell11w64
theorem load11 (k : Fin 3) : LiteralProof k 10 := by
  fin_cases k
  · exact cell11w16
  · exact cell11w32
  · exact cell11w64
#print axioms load11
end Short2755.Primary.RootGame.Alias29.Reentry
