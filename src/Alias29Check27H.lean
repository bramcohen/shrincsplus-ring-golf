import Alias29LiteralBridge
import Alias29Check27G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell27w16 : LiteralProof 0 26 := by
  constructor
  · change baseFits 16 27
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check27.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check27.result
#print axioms cell27w16
theorem cell27w32 : LiteralProof 1 26 := by
  constructor
  · change baseFits 32 27
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check27.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check27.W32.result
#print axioms cell27w32
theorem cell27w64 : LiteralProof 2 26 := by
  constructor
  · change baseFits 64 27
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check27.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check27.W64.result
#print axioms cell27w64
theorem load27 (k : Fin 3) : LiteralProof k 26 := by
  fin_cases k
  · exact cell27w16
  · exact cell27w32
  · exact cell27w64
#print axioms load27
end Short2755.Primary.RootGame.Alias29.Reentry
