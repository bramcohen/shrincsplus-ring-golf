import Alias29SafetyBundle
import Alias29Check23H
import Alias29Check23I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe23 : SizeBundle 23 := bundleOf Integer.Alias29Check23.sizeAll
#print axioms safe23
theorem row23 : SizeBundle 23 ∧ ∀ k, LiteralProof k ⟨22, by omega⟩ := ⟨safe23,load23⟩
#print axioms row23
end Short2755.Primary.RootGame.Alias29.Reentry
