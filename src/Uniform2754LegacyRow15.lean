import Alias29SafetyBundle
import Alias29Check15H
import Alias29Check15I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe15 : SizeBundle 15 := by
  constructor
  · exact Integer.Alias29Check15.size1u16
  · exact Integer.Alias29Check15.size2u16
  · exact Integer.Alias29Check15.size3u16
  · exact Integer.Alias29Check15.size4u16
  · exact Integer.Alias29Check15.size5u16
  · exact Integer.Alias29Check15.size6u16
  · exact Integer.Alias29Check15.size7u16
  · exact Integer.Alias29Check15.size8u16
  · exact Integer.Alias29Check15.size9u16
  · exact Integer.Alias29Check15.size10u16
  · exact Integer.Alias29Check15.size10u32
  · exact Integer.Alias29Check15.size10u64
#print axioms safe15
theorem row15 : SizeBundle 15 ∧ ∀ k, LiteralProof k ⟨14, by omega⟩ := ⟨safe15,load15⟩
#print axioms row15
end Short2755.Primary.RootGame.Alias29.Reentry
