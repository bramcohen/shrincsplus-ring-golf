import Alias29LiteralBridge
import Alias29Check20G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell20w16 : LiteralProof 0 19 := by
  constructor
  · change baseFits 16 20
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check20.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check20.result
#print axioms cell20w16
theorem cell20w32 : LiteralProof 1 19 := by
  constructor
  · change baseFits 32 20
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check20.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check20.W32.result
#print axioms cell20w32
theorem cell20w64 : LiteralProof 2 19 := by
  constructor
  · change baseFits 64 20
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check20.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check20.W64.result
#print axioms cell20w64
theorem load20 (k : Fin 3) : LiteralProof k 19 := by
  fin_cases k
  · exact cell20w16
  · exact cell20w32
  · exact cell20w64
#print axioms load20
end Short2755.Primary.RootGame.Alias29.Reentry
