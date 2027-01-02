import Alias29SafetyBundle
import Alias29Check19H
import Alias29Check19I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe19 : SizeBundle 19 := bundleOf Integer.Alias29Check19.sizeAll
#print axioms safe19
theorem row19 : SizeBundle 19 ∧ ∀ k, LiteralProof k ⟨18, by omega⟩ := ⟨safe19,load19⟩
#print axioms row19
end Short2755.Primary.RootGame.Alias29.Reentry
