import Alias29SafetyBundle
import Alias29Check10H
import Alias29Check10I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe10 : SizeBundle 10 := by
  constructor
  · exact Integer.Alias29Check10.size1u16
  · exact Integer.Alias29Check10.size2u16
  · exact Integer.Alias29Check10.size3u16
  · exact Integer.Alias29Check10.size4u16
  · exact Integer.Alias29Check10.size5u16
  · exact Integer.Alias29Check10.size6u16
  · exact Integer.Alias29Check10.size7u16
  · exact Integer.Alias29Check10.size8u16
  · exact Integer.Alias29Check10.size9u16
  · exact Integer.Alias29Check10.size10u16
  · exact Integer.Alias29Check10.size10u32
  · exact Integer.Alias29Check10.size10u64
#print axioms safe10
theorem row10 : SizeBundle 10 ∧ ∀ k, LiteralProof k ⟨9, by omega⟩ := ⟨safe10,load10⟩
#print axioms row10
end Short2755.Primary.RootGame.Alias29.Reentry
