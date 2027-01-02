import Alias29SafetyBundle
import Alias29Check17H
import Alias29Check17I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe17 : SizeBundle 17 := bundleOf Integer.Alias29Check17.sizeAll
#print axioms safe17
theorem row17 : SizeBundle 17 ∧ ∀ k, LiteralProof k ⟨16, by omega⟩ := ⟨safe17,load17⟩
#print axioms row17
end Short2755.Primary.RootGame.Alias29.Reentry
