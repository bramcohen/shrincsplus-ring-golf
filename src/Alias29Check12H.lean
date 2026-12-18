import Alias29LiteralBridge
import Alias29Check12G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell12w16 : LiteralProof 0 11 := by
  constructor
  · change baseFits 16 12
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check12.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check12.result
#print axioms cell12w16
theorem cell12w32 : LiteralProof 1 11 := by
  constructor
  · change baseFits 32 12
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check12.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check12.W32.result
#print axioms cell12w32
theorem cell12w64 : LiteralProof 2 11 := by
  constructor
  · change baseFits 64 12
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check12.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check12.W64.result
#print axioms cell12w64
theorem load12 (k : Fin 3) : LiteralProof k 11 := by
  fin_cases k
  · exact cell12w16
  · exact cell12w32
  · exact cell12w64
#print axioms load12
end Short2755.Primary.RootGame.Alias29.Reentry
