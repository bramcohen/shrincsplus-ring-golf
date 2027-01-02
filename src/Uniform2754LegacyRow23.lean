import Alias29SafetyBundle
import Alias29Check23H
import Alias29Check23I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe23 : SizeBundle 23 := by
  constructor
  · exact Integer.Alias29Check23.size1u16
  · exact Integer.Alias29Check23.size2u16
  · exact Integer.Alias29Check23.size3u16
  · exact Integer.Alias29Check23.size4u16
  · exact Integer.Alias29Check23.size5u16
  · exact Integer.Alias29Check23.size6u16
  · exact Integer.Alias29Check23.size7u16
  · exact Integer.Alias29Check23.size8u16
  · exact Integer.Alias29Check23.size9u16
  · exact Integer.Alias29Check23.size10u16
  · exact Integer.Alias29Check23.size10u32
  · exact Integer.Alias29Check23.size10u64
#print axioms safe23
theorem row23 : SizeBundle 23 ∧ ∀ k, LiteralProof k ⟨22, by omega⟩ := ⟨safe23,load23⟩
#print axioms row23
end Short2755.Primary.RootGame.Alias29.Reentry
