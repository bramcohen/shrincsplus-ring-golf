import Alias29SafetyBundle
import Alias29Check11H
import Alias29Check11I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe11 : SizeBundle 11 := bundleOf Integer.Alias29Check11.sizeAll
#print axioms safe11
theorem row11 : SizeBundle 11 ∧ ∀ k, LiteralProof k ⟨10, by omega⟩ := ⟨safe11,load11⟩
#print axioms row11
end Short2755.Primary.RootGame.Alias29.Reentry
