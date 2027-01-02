import Alias29SafetyBundle
import Alias29Check16H
import Alias29Check16I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe16 : SizeBundle 16 := by
  constructor
  · exact Integer.Alias29Check16.size1u16
  · exact Integer.Alias29Check16.size2u16
  · exact Integer.Alias29Check16.size3u16
  · exact Integer.Alias29Check16.size4u16
  · exact Integer.Alias29Check16.size5u16
  · exact Integer.Alias29Check16.size6u16
  · exact Integer.Alias29Check16.size7u16
  · exact Integer.Alias29Check16.size8u16
  · exact Integer.Alias29Check16.size9u16
  · exact Integer.Alias29Check16.size10u16
  · exact Integer.Alias29Check16.size10u32
  · exact Integer.Alias29Check16.size10u64
#print axioms safe16
theorem row16 : SizeBundle 16 ∧ ∀ k, LiteralProof k ⟨15, by omega⟩ := ⟨safe16,load16⟩
#print axioms row16
end Short2755.Primary.RootGame.Alias29.Reentry
