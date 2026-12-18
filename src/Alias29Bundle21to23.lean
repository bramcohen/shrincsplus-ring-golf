import Alias29SafetyBundle
import Alias29Check21H
import Alias29Check21I
import Alias29Check22H
import Alias29Check22I
import Alias29Check23H
import Alias29Check23I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe21 : SizeBundle 21 := by
  constructor
  · exact Integer.Alias29Check21.size1u16
  · exact Integer.Alias29Check21.size2u16
  · exact Integer.Alias29Check21.size3u16
  · exact Integer.Alias29Check21.size4u16
  · exact Integer.Alias29Check21.size5u16
  · exact Integer.Alias29Check21.size6u16
  · exact Integer.Alias29Check21.size7u16
  · exact Integer.Alias29Check21.size8u16
  · exact Integer.Alias29Check21.size9u16
  · exact Integer.Alias29Check21.size10u16
  · exact Integer.Alias29Check21.size10u32
  · exact Integer.Alias29Check21.size10u64
#print axioms safe21
theorem safe22 : SizeBundle 22 := by
  constructor
  · exact Integer.Alias29Check22.size1u16
  · exact Integer.Alias29Check22.size2u16
  · exact Integer.Alias29Check22.size3u16
  · exact Integer.Alias29Check22.size4u16
  · exact Integer.Alias29Check22.size5u16
  · exact Integer.Alias29Check22.size6u16
  · exact Integer.Alias29Check22.size7u16
  · exact Integer.Alias29Check22.size8u16
  · exact Integer.Alias29Check22.size9u16
  · exact Integer.Alias29Check22.size10u16
  · exact Integer.Alias29Check22.size10u32
  · exact Integer.Alias29Check22.size10u64
#print axioms safe22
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
theorem cover21to23 (i : Fin 28) (h : 21 ≤ i.val+1 ∧ i.val+1 ≤ 23) :
    SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i := by
  rcases i with ⟨i,e⟩
  simp only at h
  have hl : 20 ≤ i := by omega
  have hh : i ≤ 22 := by omega
  interval_cases i
  · exact ⟨safe21,load21⟩
  · exact ⟨safe22,load22⟩
  · exact ⟨safe23,load23⟩
#print axioms cover21to23
end Short2755.Primary.RootGame.Alias29.Reentry
