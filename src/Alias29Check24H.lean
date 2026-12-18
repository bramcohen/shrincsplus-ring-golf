import Alias29LiteralBridge
import Alias29Check24G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell24w16 : LiteralProof 0 23 := by
  constructor
  · change baseFits 16 24
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check24.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check24.result
#print axioms cell24w16
theorem cell24w32 : LiteralProof 1 23 := by
  constructor
  · change baseFits 32 24
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check24.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check24.W32.result
#print axioms cell24w32
theorem cell24w64 : LiteralProof 2 23 := by
  constructor
  · change baseFits 64 24
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check24.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check24.W64.result
#print axioms cell24w64
theorem load24 (k : Fin 3) : LiteralProof k 23 := by
  fin_cases k
  · exact cell24w16
  · exact cell24w32
  · exact cell24w64
#print axioms load24
end Short2755.Primary.RootGame.Alias29.Reentry
