import Alias29SafetyBundle
import Alias29Check17H
import Alias29Check17I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe17 : SizeBundle 17 := by
  constructor
  · exact Integer.Alias29Check17.size1u16
  · exact Integer.Alias29Check17.size2u16
  · exact Integer.Alias29Check17.size3u16
  · exact Integer.Alias29Check17.size4u16
  · exact Integer.Alias29Check17.size5u16
  · exact Integer.Alias29Check17.size6u16
  · exact Integer.Alias29Check17.size7u16
  · exact Integer.Alias29Check17.size8u16
  · exact Integer.Alias29Check17.size9u16
  · exact Integer.Alias29Check17.size10u16
  · exact Integer.Alias29Check17.size10u32
  · exact Integer.Alias29Check17.size10u64
#print axioms safe17
theorem row17 : SizeBundle 17 ∧ ∀ k, LiteralProof k ⟨16, by omega⟩ := ⟨safe17,load17⟩
#print axioms row17
end Short2755.Primary.RootGame.Alias29.Reentry
