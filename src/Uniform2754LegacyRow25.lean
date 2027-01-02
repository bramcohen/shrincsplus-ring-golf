import Alias29SafetyBundle
import Alias29Check25H
import Alias29Check25I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe25 : SizeBundle 25 := by
  constructor
  · exact Integer.Alias29Check25.size1u16
  · exact Integer.Alias29Check25.size2u16
  · exact Integer.Alias29Check25.size3u16
  · exact Integer.Alias29Check25.size4u16
  · exact Integer.Alias29Check25.size5u16
  · exact Integer.Alias29Check25.size6u16
  · exact Integer.Alias29Check25.size7u16
  · exact Integer.Alias29Check25.size8u16
  · exact Integer.Alias29Check25.size9u16
  · exact Integer.Alias29Check25.size10u16
  · exact Integer.Alias29Check25.size10u32
  · exact Integer.Alias29Check25.size10u64
#print axioms safe25
theorem row25 : SizeBundle 25 ∧ ∀ k, LiteralProof k ⟨24, by omega⟩ := ⟨safe25,load25⟩
#print axioms row25
end Short2755.Primary.RootGame.Alias29.Reentry
