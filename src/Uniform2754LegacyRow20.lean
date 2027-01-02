import Alias29SafetyBundle
import Alias29Check20H
import Alias29Check20I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe20 : SizeBundle 20 := bundleOf Integer.Alias29Check20.sizeAll
#print axioms safe20
theorem row20 : SizeBundle 20 ∧ ∀ k, LiteralProof k ⟨19, by omega⟩ := ⟨safe20,load20⟩
#print axioms row20
end Short2755.Primary.RootGame.Alias29.Reentry
