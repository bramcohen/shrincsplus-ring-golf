import Alias29SafetyBundle
import Alias29Check25H
import Alias29Check25I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe25 : SizeBundle 25 := bundleOf Integer.Alias29Check25.sizeAll
#print axioms safe25
theorem row25 : SizeBundle 25 ∧ ∀ k, LiteralProof k ⟨24, by omega⟩ := ⟨safe25,load25⟩
#print axioms row25
end Short2755.Primary.RootGame.Alias29.Reentry
