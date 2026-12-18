import Alias29LiteralBridge
import Alias29Check22G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell22w16 : LiteralProof 0 21 := by
  constructor
  · change baseFits 16 22
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check22.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check22.result
#print axioms cell22w16
theorem cell22w32 : LiteralProof 1 21 := by
  constructor
  · change baseFits 32 22
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check22.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check22.W32.result
#print axioms cell22w32
theorem cell22w64 : LiteralProof 2 21 := by
  constructor
  · change baseFits 64 22
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check22.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check22.W64.result
#print axioms cell22w64
theorem load22 (k : Fin 3) : LiteralProof k 21 := by
  fin_cases k
  · exact cell22w16
  · exact cell22w32
  · exact cell22w64
#print axioms load22
end Short2755.Primary.RootGame.Alias29.Reentry
