import Alias29LiteralBridge
import Alias29Check09G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell09w16 : LiteralProof 0 8 := by
  constructor
  · change baseFits 16 9
    unfold baseFits
    intro i h k; omega
  · exact _root_.Alias29.Integer.Alias29Check09.result
#print axioms cell09w16
theorem cell09w32 : LiteralProof 1 8 := by
  constructor
  · change baseFits 32 9
    unfold baseFits
    intro i h k; omega
  · exact _root_.Alias29.Integer.Alias29Check09.W32.result
#print axioms cell09w32
theorem cell09w64 : LiteralProof 2 8 := by
  constructor
  · change baseFits 64 9
    unfold baseFits
    intro i h k; omega
  · exact _root_.Alias29.Integer.Alias29Check09.W64.result
#print axioms cell09w64
theorem load09 (k : Fin 3) : LiteralProof k 8 := by
  fin_cases k
  · exact cell09w16
  · exact cell09w32
  · exact cell09w64
#print axioms load09
end Short2755.Primary.RootGame.Alias29.Reentry

-- probe untimed40 1231
