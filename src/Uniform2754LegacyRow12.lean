import Alias29SafetyBundle
import Alias29Check12H
import Alias29Check12I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe12 : SizeBundle 12 := by
  constructor
  · exact Integer.Alias29Check12.size1u16
  · exact Integer.Alias29Check12.size2u16
  · exact Integer.Alias29Check12.size3u16
  · exact Integer.Alias29Check12.size4u16
  · exact Integer.Alias29Check12.size5u16
  · exact Integer.Alias29Check12.size6u16
  · exact Integer.Alias29Check12.size7u16
  · exact Integer.Alias29Check12.size8u16
  · exact Integer.Alias29Check12.size9u16
  · exact Integer.Alias29Check12.size10u16
  · exact Integer.Alias29Check12.size10u32
  · exact Integer.Alias29Check12.size10u64
#print axioms safe12
theorem row12 : SizeBundle 12 ∧ ∀ k, LiteralProof k ⟨11, by omega⟩ := ⟨safe12,load12⟩
#print axioms row12
end Short2755.Primary.RootGame.Alias29.Reentry
