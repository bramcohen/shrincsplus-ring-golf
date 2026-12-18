import Alias29LiteralBridge
import Alias29Check26G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell26w16 : LiteralProof 0 25 := by
  constructor
  · change baseFits 16 26
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check26.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check26.result
#print axioms cell26w16
theorem cell26w32 : LiteralProof 1 25 := by
  constructor
  · change baseFits 32 26
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check26.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check26.W32.result
#print axioms cell26w32
theorem cell26w64 : LiteralProof 2 25 := by
  constructor
  · change baseFits 64 26
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check26.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check26.W64.result
#print axioms cell26w64
theorem load26 (k : Fin 3) : LiteralProof k 25 := by
  fin_cases k
  · exact cell26w16
  · exact cell26w32
  · exact cell26w64
#print axioms load26
end Short2755.Primary.RootGame.Alias29.Reentry
