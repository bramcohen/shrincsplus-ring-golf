import Alias29SafetyBundle
import Alias29Check27H
import Alias29Check27I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe27 : SizeBundle 27 := bundleOf Integer.Alias29Check27.sizeAll
#print axioms safe27
theorem row27 : SizeBundle 27 ∧ ∀ k, LiteralProof k ⟨26, by omega⟩ := ⟨safe27,load27⟩
#print axioms row27
end Short2755.Primary.RootGame.Alias29.Reentry
