import Alias29LiteralBridge
import Alias29Check15G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell15w16 : LiteralProof 0 14 := by
  constructor
  · change baseFits 16 15
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check15.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check15.result
#print axioms cell15w16
theorem cell15w32 : LiteralProof 1 14 := by
  constructor
  · change baseFits 32 15
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check15.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check15.W32.result
#print axioms cell15w32
theorem cell15w64 : LiteralProof 2 14 := by
  constructor
  · change baseFits 64 15
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check15.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check15.W64.result
#print axioms cell15w64
theorem load15 (k : Fin 3) : LiteralProof k 14 := by
  fin_cases k
  · exact cell15w16
  · exact cell15w32
  · exact cell15w64
#print axioms load15
end Short2755.Primary.RootGame.Alias29.Reentry
