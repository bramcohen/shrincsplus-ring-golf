import Alias29LiteralBridge
import Alias29Check08G
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1300000
theorem cell08w16 : LiteralProof 0 7 := by
  constructor
  · change baseFits 16 8
    unfold baseFits
    intro i h k; omega
  · exact _root_.Alias29.Integer.Alias29Check08.result
#print axioms cell08w16
theorem cell08w32 : LiteralProof 1 7 := by
  constructor
  · change baseFits 32 8
    unfold baseFits
    intro i h k; omega
  · exact _root_.Alias29.Integer.Alias29Check08.W32.result
#print axioms cell08w32
theorem cell08w64 : LiteralProof 2 7 := by
  constructor
  · change baseFits 64 8
    unfold baseFits
    intro i h k; omega
  · exact _root_.Alias29.Integer.Alias29Check08.W64.result
#print axioms cell08w64
theorem load08 (k : Fin 3) : LiteralProof k 7 := by
  fin_cases k
  · exact cell08w16
  · exact cell08w32
  · exact cell08w64
#print axioms load08
end Short2755.Primary.RootGame.Alias29.Reentry
