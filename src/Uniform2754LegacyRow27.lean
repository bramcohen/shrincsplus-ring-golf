import Alias29SafetyBundle
import Alias29Check27H
import Alias29Check27I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe27 : SizeBundle 27 := by
  constructor
  · exact Integer.Alias29Check27.size1u16
  · exact Integer.Alias29Check27.size2u16
  · exact Integer.Alias29Check27.size3u16
  · exact Integer.Alias29Check27.size4u16
  · exact Integer.Alias29Check27.size5u16
  · exact Integer.Alias29Check27.size6u16
  · exact Integer.Alias29Check27.size7u16
  · exact Integer.Alias29Check27.size8u16
  · exact Integer.Alias29Check27.size9u16
  · exact Integer.Alias29Check27.size10u16
  · exact Integer.Alias29Check27.size10u32
  · exact Integer.Alias29Check27.size10u64
#print axioms safe27
theorem row27 : SizeBundle 27 ∧ ∀ k, LiteralProof k ⟨26, by omega⟩ := ⟨safe27,load27⟩
#print axioms row27
end Short2755.Primary.RootGame.Alias29.Reentry
