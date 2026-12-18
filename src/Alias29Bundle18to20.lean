import Alias29SafetyBundle
import Alias29Check18H
import Alias29Check18I
import Alias29Check19H
import Alias29Check19I
import Alias29Check20H
import Alias29Check20I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe18 : SizeBundle 18 := by
  constructor
  · exact Integer.Alias29Check18.size1u16
  · exact Integer.Alias29Check18.size2u16
  · exact Integer.Alias29Check18.size3u16
  · exact Integer.Alias29Check18.size4u16
  · exact Integer.Alias29Check18.size5u16
  · exact Integer.Alias29Check18.size6u16
  · exact Integer.Alias29Check18.size7u16
  · exact Integer.Alias29Check18.size8u16
  · exact Integer.Alias29Check18.size9u16
  · exact Integer.Alias29Check18.size10u16
  · exact Integer.Alias29Check18.size10u32
  · exact Integer.Alias29Check18.size10u64
#print axioms safe18
theorem safe19 : SizeBundle 19 := by
  constructor
  · exact Integer.Alias29Check19.size1u16
  · exact Integer.Alias29Check19.size2u16
  · exact Integer.Alias29Check19.size3u16
  · exact Integer.Alias29Check19.size4u16
  · exact Integer.Alias29Check19.size5u16
  · exact Integer.Alias29Check19.size6u16
  · exact Integer.Alias29Check19.size7u16
  · exact Integer.Alias29Check19.size8u16
  · exact Integer.Alias29Check19.size9u16
  · exact Integer.Alias29Check19.size10u16
  · exact Integer.Alias29Check19.size10u32
  · exact Integer.Alias29Check19.size10u64
#print axioms safe19
theorem safe20 : SizeBundle 20 := by
  constructor
  · exact Integer.Alias29Check20.size1u16
  · exact Integer.Alias29Check20.size2u16
  · exact Integer.Alias29Check20.size3u16
  · exact Integer.Alias29Check20.size4u16
  · exact Integer.Alias29Check20.size5u16
  · exact Integer.Alias29Check20.size6u16
  · exact Integer.Alias29Check20.size7u16
  · exact Integer.Alias29Check20.size8u16
  · exact Integer.Alias29Check20.size9u16
  · exact Integer.Alias29Check20.size10u16
  · exact Integer.Alias29Check20.size10u32
  · exact Integer.Alias29Check20.size10u64
#print axioms safe20
theorem cover18to20 (i : Fin 28) (h : 18 ≤ i.val+1 ∧ i.val+1 ≤ 20) :
    SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i := by
  rcases i with ⟨i,e⟩
  simp only at h
  have hl : 17 ≤ i := by omega
  have hh : i ≤ 19 := by omega
  interval_cases i
  · exact ⟨safe18,load18⟩
  · exact ⟨safe19,load19⟩
  · exact ⟨safe20,load20⟩
#print axioms cover18to20
end Short2755.Primary.RootGame.Alias29.Reentry
