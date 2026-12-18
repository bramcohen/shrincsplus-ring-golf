import Alias29LiteralBridge
import Alias29Check18G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell18w16 : LiteralProof 0 17 := by
  constructor
  · change baseFits 16 18
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check18.B11]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check18.result
#print axioms cell18w16
theorem cell18w32 : LiteralProof 1 17 := by
  constructor
  · change baseFits 32 18
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check18.W32.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check18.W32.result
#print axioms cell18w32
theorem cell18w64 : LiteralProof 2 17 := by
  constructor
  · change baseFits 64 18
    unfold baseFits
    rw [←_root_.Alias29.Integer.Alias29Check18.W64.GK]
    decide +kernel
  · exact _root_.Alias29.Integer.Alias29Check18.W64.result
#print axioms cell18w64
theorem load18 (k : Fin 3) : LiteralProof k 17 := by
  fin_cases k
  · exact cell18w16
  · exact cell18w32
  · exact cell18w64
#print axioms load18
end Short2755.Primary.RootGame.Alias29.Reentry
