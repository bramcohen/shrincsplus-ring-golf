import Alias29LiteralBridge
import Alias29Check07G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell07w16 : LiteralProof 0 6 := by
  constructor
  · change baseFits 16 7
    unfold baseFits
    intro i h k; omega
  · exact _root_.Alias29.Integer.Alias29Check07.result
#print axioms cell07w16
theorem cell07w32 : LiteralProof 1 6 := by
  constructor
  · change baseFits 32 7
    unfold baseFits
    intro i h k; omega
  · exact _root_.Alias29.Integer.Alias29Check07.W32.result
#print axioms cell07w32
theorem cell07w64 : LiteralProof 2 6 := by
  constructor
  · change baseFits 64 7
    unfold baseFits
    intro i h k; omega
  · exact _root_.Alias29.Integer.Alias29Check07.W64.result
#print axioms cell07w64
theorem load07 (k : Fin 3) : LiteralProof k 6 := by
  fin_cases k
  · exact cell07w16
  · exact cell07w32
  · exact cell07w64
#print axioms load07
end Short2755.Primary.RootGame.Alias29.Reentry
