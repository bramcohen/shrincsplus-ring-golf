import Alias29SafetyBundle
import Alias29Check09H
import Alias29Check09I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe09 : SizeBundle 9 := bundleOf Integer.Alias29Check09.sizeAll
#print axioms safe09
theorem row9 : SizeBundle 9 ∧ ∀ k, LiteralProof k ⟨8, by omega⟩ := ⟨safe09,load09⟩
#print axioms row9
end Short2755.Primary.RootGame.Alias29.Reentry
