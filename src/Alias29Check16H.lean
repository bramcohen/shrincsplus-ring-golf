import Alias29LiteralBridge
import Alias29Check16G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell16w16 : LiteralProof 0 15 := by
  constructor
  · change baseFits 16 16
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check16.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check16.result
#print axioms cell16w16
theorem cell16w32 : LiteralProof 1 15 := by
  constructor
  · change baseFits 32 16
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check16.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check16.W32.result
#print axioms cell16w32
theorem cell16w64 : LiteralProof 2 15 := by
  constructor
  · change baseFits 64 16
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check16.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check16.W64.result
#print axioms cell16w64
theorem load16 (k : Fin 3) : LiteralProof k 15 := by
  fin_cases k
  · exact cell16w16
  · exact cell16w32
  · exact cell16w64
#print axioms load16
end Short2755.Primary.RootGame.Alias29.Reentry
