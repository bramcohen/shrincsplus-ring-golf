import Alias29LiteralBridge
import Alias29Check10G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell10w16 : LiteralProof 0 9 := by
  constructor
  · change baseFits 16 10
    unfold baseFits
    intro i h k; omega
  · exact _root_.Alias29.Integer.Alias29Check10.result
#print axioms cell10w16
theorem cell10w32 : LiteralProof 1 9 := by
  constructor
  · change baseFits 32 10
    unfold baseFits
    intro i h k; omega
  · exact _root_.Alias29.Integer.Alias29Check10.W32.result
#print axioms cell10w32
theorem cell10w64 : LiteralProof 2 9 := by
  constructor
  · change baseFits 64 10
    unfold baseFits
    intro i h k; omega
  · exact _root_.Alias29.Integer.Alias29Check10.W64.result
#print axioms cell10w64
theorem load10 (k : Fin 3) : LiteralProof k 9 := by
  fin_cases k
  · exact cell10w16
  · exact cell10w32
  · exact cell10w64
#print axioms load10
end Short2755.Primary.RootGame.Alias29.Reentry

-- probe untimed40 1231
