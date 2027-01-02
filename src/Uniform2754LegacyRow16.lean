import Alias29SafetyBundle
import Alias29Check16H
import Alias29Check16I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe16 : SizeBundle 16 := bundleOf Integer.Alias29Check16.sizeAll
#print axioms safe16
theorem row16 : SizeBundle 16 ∧ ∀ k, LiteralProof k ⟨15, by omega⟩ := ⟨safe16,load16⟩
#print axioms row16
end Short2755.Primary.RootGame.Alias29.Reentry
