import Alias29SafetyBundle
import Alias29Check07H
import Alias29Check07I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe07 : SizeBundle 7 := by
  constructor
  · exact Integer.Alias29Check07.size1u16
  · exact Integer.Alias29Check07.size2u16
  · exact Integer.Alias29Check07.size3u16
  · exact Integer.Alias29Check07.size4u16
  · exact Integer.Alias29Check07.size5u16
  · exact Integer.Alias29Check07.size6u16
  · exact Integer.Alias29Check07.size7u16
  · exact Integer.Alias29Check07.size8u16
  · exact Integer.Alias29Check07.size9u16
  · exact Integer.Alias29Check07.size10u16
  · exact Integer.Alias29Check07.size10u32
  · exact Integer.Alias29Check07.size10u64
#print axioms safe07
theorem row7 : SizeBundle 7 ∧ ∀ k, LiteralProof k ⟨6, by omega⟩ := ⟨safe07,load07⟩
#print axioms row7
end Short2755.Primary.RootGame.Alias29.Reentry
