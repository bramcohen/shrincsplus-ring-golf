import Alias29SafetyBundle
import Alias29Check21H
import Alias29Check21I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe21 : SizeBundle 21 := bundleOf Integer.Alias29Check21.sizeAll
#print axioms safe21
theorem row21 : SizeBundle 21 ∧ ∀ k, LiteralProof k ⟨20, by omega⟩ := ⟨safe21,load21⟩
#print axioms row21
end Short2755.Primary.RootGame.Alias29.Reentry
