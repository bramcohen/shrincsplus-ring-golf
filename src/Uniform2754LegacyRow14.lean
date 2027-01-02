import Alias29SafetyBundle
import Alias29Check14H
import Alias29Check14I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe14 : SizeBundle 14 := bundleOf Integer.Alias29Check14.sizeAll
#print axioms safe14
theorem row14 : SizeBundle 14 ∧ ∀ k, LiteralProof k ⟨13, by omega⟩ := ⟨safe14,load14⟩
#print axioms row14
end Short2755.Primary.RootGame.Alias29.Reentry
