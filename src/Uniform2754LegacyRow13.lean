import Alias29SafetyBundle
import Alias29Check13H
import Alias29Check13I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe13 : SizeBundle 13 := bundleOf Integer.Alias29Check13.sizeAll
#print axioms safe13
theorem row13 : SizeBundle 13 ∧ ∀ k, LiteralProof k ⟨12, by omega⟩ := ⟨safe13,load13⟩
#print axioms row13
end Short2755.Primary.RootGame.Alias29.Reentry
