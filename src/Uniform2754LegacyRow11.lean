import Alias29SafetyBundle
import Alias29Check11H
import Alias29Check11I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe11 : SizeBundle 11 := by
  constructor
  · exact Integer.Alias29Check11.size1u16
  · exact Integer.Alias29Check11.size2u16
  · exact Integer.Alias29Check11.size3u16
  · exact Integer.Alias29Check11.size4u16
  · exact Integer.Alias29Check11.size5u16
  · exact Integer.Alias29Check11.size6u16
  · exact Integer.Alias29Check11.size7u16
  · exact Integer.Alias29Check11.size8u16
  · exact Integer.Alias29Check11.size9u16
  · exact Integer.Alias29Check11.size10u16
  · exact Integer.Alias29Check11.size10u32
  · exact Integer.Alias29Check11.size10u64
#print axioms safe11
theorem row11 : SizeBundle 11 ∧ ∀ k, LiteralProof k ⟨10, by omega⟩ := ⟨safe11,load11⟩
#print axioms row11
end Short2755.Primary.RootGame.Alias29.Reentry
