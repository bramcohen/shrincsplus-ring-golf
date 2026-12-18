import Alias29LiteralBridge
import Alias29Check13G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell13w16 : LiteralProof 0 12 := by
  constructor
  · change baseFits 16 13
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check13.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check13.result
#print axioms cell13w16
theorem cell13w32 : LiteralProof 1 12 := by
  constructor
  · change baseFits 32 13
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check13.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check13.W32.result
#print axioms cell13w32
theorem cell13w64 : LiteralProof 2 12 := by
  constructor
  · change baseFits 64 13
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check13.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check13.W64.result
#print axioms cell13w64
theorem load13 (k : Fin 3) : LiteralProof k 12 := by
  fin_cases k
  · exact cell13w16
  · exact cell13w32
  · exact cell13w64
#print axioms load13
end Short2755.Primary.RootGame.Alias29.Reentry
