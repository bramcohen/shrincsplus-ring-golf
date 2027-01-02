import Alias29SafetyBundle
import Alias29Check26H
import Alias29Check26I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe26 : SizeBundle 26 := bundleOf Integer.Alias29Check26.sizeAll
#print axioms safe26
theorem row26 : SizeBundle 26 ∧ ∀ k, LiteralProof k ⟨25, by omega⟩ := ⟨safe26,load26⟩
#print axioms row26
end Short2755.Primary.RootGame.Alias29.Reentry
