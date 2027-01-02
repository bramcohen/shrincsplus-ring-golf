import Alias29SafetyBundle
import Alias29Check18H
import Alias29Check18I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe18 : SizeBundle 18 := bundleOf Integer.Alias29Check18.sizeAll
#print axioms safe18
theorem row18 : SizeBundle 18 ∧ ∀ k, LiteralProof k ⟨17, by omega⟩ := ⟨safe18,load18⟩
#print axioms row18
end Short2755.Primary.RootGame.Alias29.Reentry
