import Alias29SafetyBundle
import Alias29Check08H
import Alias29Check08I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe08 : SizeBundle 8 := by
  constructor
  · exact Integer.Alias29Check08.size1u16
  · exact Integer.Alias29Check08.size2u16
  · exact Integer.Alias29Check08.size3u16
  · exact Integer.Alias29Check08.size4u16
  · exact Integer.Alias29Check08.size5u16
  · exact Integer.Alias29Check08.size6u16
  · exact Integer.Alias29Check08.size7u16
  · exact Integer.Alias29Check08.size8u16
  · exact Integer.Alias29Check08.size9u16
  · exact Integer.Alias29Check08.size10u16
  · exact Integer.Alias29Check08.size10u32
  · exact Integer.Alias29Check08.size10u64
#print axioms safe08
theorem row8 : SizeBundle 8 ∧ ∀ k, LiteralProof k ⟨7, by omega⟩ := ⟨safe08,load08⟩
#print axioms row8
end Short2755.Primary.RootGame.Alias29.Reentry
