import Alias29SafetyBundle
import Alias29Check15H
import Alias29Check15I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe15 : SizeBundle 15 := bundleOf Integer.Alias29Check15.sizeAll
#print axioms safe15
theorem row15 : SizeBundle 15 ∧ ∀ k, LiteralProof k ⟨14, by omega⟩ := ⟨safe15,load15⟩
#print axioms row15
end Short2755.Primary.RootGame.Alias29.Reentry
