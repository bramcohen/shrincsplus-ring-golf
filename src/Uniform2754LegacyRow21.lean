import Alias29SafetyBundle
import Alias29Check21H
import Alias29Check21I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe21 : SizeBundle 21 := by
  constructor
  · exact Integer.Alias29Check21.size1u16
  · exact Integer.Alias29Check21.size2u16
  · exact Integer.Alias29Check21.size3u16
  · exact Integer.Alias29Check21.size4u16
  · exact Integer.Alias29Check21.size5u16
  · exact Integer.Alias29Check21.size6u16
  · exact Integer.Alias29Check21.size7u16
  · exact Integer.Alias29Check21.size8u16
  · exact Integer.Alias29Check21.size9u16
  · exact Integer.Alias29Check21.size10u16
  · exact Integer.Alias29Check21.size10u32
  · exact Integer.Alias29Check21.size10u64
#print axioms safe21
theorem row21 : SizeBundle 21 ∧ ∀ k, LiteralProof k ⟨20, by omega⟩ := ⟨safe21,load21⟩
#print axioms row21
end Short2755.Primary.RootGame.Alias29.Reentry
