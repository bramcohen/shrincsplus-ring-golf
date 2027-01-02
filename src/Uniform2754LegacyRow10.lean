import Alias29SafetyBundle
import Alias29Check10H
import Alias29Check10I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe10 : SizeBundle 10 := bundleOf Integer.Alias29Check10.sizeAll
#print axioms safe10
theorem row10 : SizeBundle 10 ∧ ∀ k, LiteralProof k ⟨9, by omega⟩ := ⟨safe10,load10⟩
#print axioms row10
end Short2755.Primary.RootGame.Alias29.Reentry
