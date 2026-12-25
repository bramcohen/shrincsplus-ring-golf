import Alias29SafetyBundle
import Alias29Check13H
import Alias29Check13I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe13 : SizeBundle 13 := by
  constructor
  · exact Integer.Alias29Check13.size1u16
  · exact Integer.Alias29Check13.size2u16
  · exact Integer.Alias29Check13.size3u16
  · exact Integer.Alias29Check13.size4u16
  · exact Integer.Alias29Check13.size5u16
  · exact Integer.Alias29Check13.size6u16
  · exact Integer.Alias29Check13.size7u16
  · exact Integer.Alias29Check13.size8u16
  · exact Integer.Alias29Check13.size9u16
  · exact Integer.Alias29Check13.size10u16
  · exact Integer.Alias29Check13.size10u32
  · exact Integer.Alias29Check13.size10u64
#print axioms safe13
theorem row13 : SizeBundle 13 ∧ ∀ k, LiteralProof k ⟨12, by omega⟩ := ⟨safe13,load13⟩
#print axioms row13
end Short2755.Primary.RootGame.Alias29.Reentry
