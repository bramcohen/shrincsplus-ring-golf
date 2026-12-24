import Alias29SafetyBundle
import Alias29Check22H
import Alias29Check22I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe22 : SizeBundle 22 := by
  constructor
  · exact Integer.Alias29Check22.size1u16
  · exact Integer.Alias29Check22.size2u16
  · exact Integer.Alias29Check22.size3u16
  · exact Integer.Alias29Check22.size4u16
  · exact Integer.Alias29Check22.size5u16
  · exact Integer.Alias29Check22.size6u16
  · exact Integer.Alias29Check22.size7u16
  · exact Integer.Alias29Check22.size8u16
  · exact Integer.Alias29Check22.size9u16
  · exact Integer.Alias29Check22.size10u16
  · exact Integer.Alias29Check22.size10u32
  · exact Integer.Alias29Check22.size10u64
#print axioms safe22
theorem row22 : SizeBundle 22 ∧ ∀ k, LiteralProof k ⟨21, by omega⟩ := ⟨safe22,load22⟩
#print axioms row22
end Short2755.Primary.RootGame.Alias29.Reentry
