import Alias29LiteralBridge
import Alias29Check28G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell28w16 : LiteralProof 0 27 := by
  constructor
  · change baseFits 16 28
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check28.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check28.result
#print axioms cell28w16
theorem cell28w32 : LiteralProof 1 27 := by
  constructor
  · change baseFits 32 28
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check28.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check28.W32.result
#print axioms cell28w32
theorem cell28w64 : LiteralProof 2 27 := by
  constructor
  · change baseFits 64 28
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check28.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check28.W64.result
#print axioms cell28w64
theorem load28 (k : Fin 3) : LiteralProof k 27 := by
  fin_cases k
  · exact cell28w16
  · exact cell28w32
  · exact cell28w64
#print axioms load28
end Short2755.Primary.RootGame.Alias29.Reentry
