import Alias29LiteralBridge
import Alias29Check23G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell23w16 : LiteralProof 0 22 := by
  constructor
  · change baseFits 16 23
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check23.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check23.result
#print axioms cell23w16
theorem cell23w32 : LiteralProof 1 22 := by
  constructor
  · change baseFits 32 23
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check23.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check23.W32.result
#print axioms cell23w32
theorem cell23w64 : LiteralProof 2 22 := by
  constructor
  · change baseFits 64 23
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check23.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check23.W64.result
#print axioms cell23w64
theorem load23 (k : Fin 3) : LiteralProof k 22 := by
  fin_cases k
  · exact cell23w16
  · exact cell23w32
  · exact cell23w64
#print axioms load23
end Short2755.Primary.RootGame.Alias29.Reentry
