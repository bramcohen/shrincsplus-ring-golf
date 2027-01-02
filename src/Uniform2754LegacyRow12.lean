import Alias29SafetyBundle
import Alias29Check12H
import Alias29Check12I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe12 : SizeBundle 12 := bundleOf Integer.Alias29Check12.sizeAll
#print axioms safe12
theorem row12 : SizeBundle 12 ∧ ∀ k, LiteralProof k ⟨11, by omega⟩ := ⟨safe12,load12⟩
#print axioms row12
end Short2755.Primary.RootGame.Alias29.Reentry
