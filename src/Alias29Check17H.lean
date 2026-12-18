import Alias29LiteralBridge
import Alias29Check17G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell17w16 : LiteralProof 0 16 := by
  constructor
  · change baseFits 16 17
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check17.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check17.result
#print axioms cell17w16
theorem cell17w32 : LiteralProof 1 16 := by
  constructor
  · change baseFits 32 17
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check17.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check17.W32.result
#print axioms cell17w32
theorem cell17w64 : LiteralProof 2 16 := by
  constructor
  · change baseFits 64 17
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check17.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check17.W64.result
#print axioms cell17w64
theorem load17 (k : Fin 3) : LiteralProof k 16 := by
  fin_cases k
  · exact cell17w16
  · exact cell17w32
  · exact cell17w64
#print axioms load17
end Short2755.Primary.RootGame.Alias29.Reentry
