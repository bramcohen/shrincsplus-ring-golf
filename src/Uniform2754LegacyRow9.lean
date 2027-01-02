import Alias29SafetyBundle
import Alias29Check09H
import Alias29Check09I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe09 : SizeBundle 9 := by
  constructor
  · exact Integer.Alias29Check09.size1u16
  · exact Integer.Alias29Check09.size2u16
  · exact Integer.Alias29Check09.size3u16
  · exact Integer.Alias29Check09.size4u16
  · exact Integer.Alias29Check09.size5u16
  · exact Integer.Alias29Check09.size6u16
  · exact Integer.Alias29Check09.size7u16
  · exact Integer.Alias29Check09.size8u16
  · exact Integer.Alias29Check09.size9u16
  · exact Integer.Alias29Check09.size10u16
  · exact Integer.Alias29Check09.size10u32
  · exact Integer.Alias29Check09.size10u64
#print axioms safe09
theorem row9 : SizeBundle 9 ∧ ∀ k, LiteralProof k ⟨8, by omega⟩ := ⟨safe09,load09⟩
#print axioms row9
end Short2755.Primary.RootGame.Alias29.Reentry
