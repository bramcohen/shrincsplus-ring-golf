import Alias29LiteralBridge
import Alias29Check19G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell19w16 : LiteralProof 0 18 := by
  constructor
  · change baseFits 16 19
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check19.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check19.result
#print axioms cell19w16
theorem cell19w32 : LiteralProof 1 18 := by
  constructor
  · change baseFits 32 19
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check19.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check19.W32.result
#print axioms cell19w32
theorem cell19w64 : LiteralProof 2 18 := by
  constructor
  · change baseFits 64 19
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check19.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check19.W64.result
#print axioms cell19w64
theorem load19 (k : Fin 3) : LiteralProof k 18 := by
  fin_cases k
  · exact cell19w16
  · exact cell19w32
  · exact cell19w64
#print axioms load19
end Short2755.Primary.RootGame.Alias29.Reentry
