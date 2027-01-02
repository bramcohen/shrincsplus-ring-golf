import Alias29SafetyBundle
import Alias29Check28H
import Alias29Check28I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe28 : SizeBundle 28 := bundleOf Integer.Alias29Check28.sizeAll
#print axioms safe28
theorem row28 : SizeBundle 28 ∧ ∀ k, LiteralProof k ⟨27, by omega⟩ := ⟨safe28,load28⟩
#print axioms row28
end Short2755.Primary.RootGame.Alias29.Reentry
