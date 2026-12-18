import Alias29LiteralBridge
import Alias29Check14G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell14w16 : LiteralProof 0 13 := by
  constructor
  · change baseFits 16 14
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check14.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check14.result
#print axioms cell14w16
theorem cell14w32 : LiteralProof 1 13 := by
  constructor
  · change baseFits 32 14
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check14.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check14.W32.result
#print axioms cell14w32
theorem cell14w64 : LiteralProof 2 13 := by
  constructor
  · change baseFits 64 14
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check14.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check14.W64.result
#print axioms cell14w64
theorem load14 (k : Fin 3) : LiteralProof k 13 := by
  fin_cases k
  · exact cell14w16
  · exact cell14w32
  · exact cell14w64
#print axioms load14
end Short2755.Primary.RootGame.Alias29.Reentry
