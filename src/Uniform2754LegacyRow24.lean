import Alias29SafetyBundle
import Alias29Check24H
import Alias29Check24I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe24 : SizeBundle 24 := bundleOf Integer.Alias29Check24.sizeAll
#print axioms safe24
theorem row24 : SizeBundle 24 ∧ ∀ k, LiteralProof k ⟨23, by omega⟩ := ⟨safe24,load24⟩
#print axioms row24
end Short2755.Primary.RootGame.Alias29.Reentry
