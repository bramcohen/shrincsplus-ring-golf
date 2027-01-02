import Alias29SafetyBundle
import Alias29Check08H
import Alias29Check08I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe08 : SizeBundle 8 := bundleOf Integer.Alias29Check08.sizeAll
#print axioms safe08
theorem row8 : SizeBundle 8 ∧ ∀ k, LiteralProof k ⟨7, by omega⟩ := ⟨safe08,load08⟩
#print axioms row8
end Short2755.Primary.RootGame.Alias29.Reentry
