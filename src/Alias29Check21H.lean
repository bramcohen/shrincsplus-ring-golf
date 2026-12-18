import Alias29LiteralBridge
import Alias29Check21G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell21w16 : LiteralProof 0 20 := by
  constructor
  · change baseFits 16 21
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check21.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check21.result
#print axioms cell21w16
theorem cell21w32 : LiteralProof 1 20 := by
  constructor
  · change baseFits 32 21
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check21.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check21.W32.result
#print axioms cell21w32
theorem cell21w64 : LiteralProof 2 20 := by
  constructor
  · change baseFits 64 21
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check21.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check21.W64.result
#print axioms cell21w64
theorem load21 (k : Fin 3) : LiteralProof k 20 := by
  fin_cases k
  · exact cell21w16
  · exact cell21w32
  · exact cell21w64
#print axioms load21
end Short2755.Primary.RootGame.Alias29.Reentry
