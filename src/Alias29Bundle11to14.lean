import Alias29SafetyBundle
import Alias29Check11H
import Alias29Check11I
import Alias29Check12H
import Alias29Check12I
import Alias29Check13H
import Alias29Check13I
import Alias29Check14H
import Alias29Check14I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe11 : SizeBundle 11 := by
  constructor
  · exact Integer.Alias29Check11.size1u16
  · exact Integer.Alias29Check11.size2u16
  · exact Integer.Alias29Check11.size3u16
  · exact Integer.Alias29Check11.size4u16
  · exact Integer.Alias29Check11.size5u16
  · exact Integer.Alias29Check11.size6u16
  · exact Integer.Alias29Check11.size7u16
  · exact Integer.Alias29Check11.size8u16
  · exact Integer.Alias29Check11.size9u16
  · exact Integer.Alias29Check11.size10u16
  · exact Integer.Alias29Check11.size10u32
  · exact Integer.Alias29Check11.size10u64
#print axioms safe11
theorem safe12 : SizeBundle 12 := by
  constructor
  · exact Integer.Alias29Check12.size1u16
  · exact Integer.Alias29Check12.size2u16
  · exact Integer.Alias29Check12.size3u16
  · exact Integer.Alias29Check12.size4u16
  · exact Integer.Alias29Check12.size5u16
  · exact Integer.Alias29Check12.size6u16
  · exact Integer.Alias29Check12.size7u16
  · exact Integer.Alias29Check12.size8u16
  · exact Integer.Alias29Check12.size9u16
  · exact Integer.Alias29Check12.size10u16
  · exact Integer.Alias29Check12.size10u32
  · exact Integer.Alias29Check12.size10u64
#print axioms safe12
theorem safe13 : SizeBundle 13 := by
  constructor
  · exact Integer.Alias29Check13.size1u16
  · exact Integer.Alias29Check13.size2u16
  · exact Integer.Alias29Check13.size3u16
  · exact Integer.Alias29Check13.size4u16
  · exact Integer.Alias29Check13.size5u16
  · exact Integer.Alias29Check13.size6u16
  · exact Integer.Alias29Check13.size7u16
  · exact Integer.Alias29Check13.size8u16
  · exact Integer.Alias29Check13.size9u16
  · exact Integer.Alias29Check13.size10u16
  · exact Integer.Alias29Check13.size10u32
  · exact Integer.Alias29Check13.size10u64
#print axioms safe13
theorem safe14 : SizeBundle 14 := by
  constructor
  · exact Integer.Alias29Check14.size1u16
  · exact Integer.Alias29Check14.size2u16
  · exact Integer.Alias29Check14.size3u16
  · exact Integer.Alias29Check14.size4u16
  · exact Integer.Alias29Check14.size5u16
  · exact Integer.Alias29Check14.size6u16
  · exact Integer.Alias29Check14.size7u16
  · exact Integer.Alias29Check14.size8u16
  · exact Integer.Alias29Check14.size9u16
  · exact Integer.Alias29Check14.size10u16
  · exact Integer.Alias29Check14.size10u32
  · exact Integer.Alias29Check14.size10u64
#print axioms safe14
theorem cover11to14 (i : Fin 28) (h : 11 ≤ i.val+1 ∧ i.val+1 ≤ 14) :
    SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i := by
  rcases i with ⟨i,e⟩
  simp only at h
  have hl : 10 ≤ i := by omega
  have hh : i ≤ 13 := by omega
  interval_cases i
  · exact ⟨safe11,load11⟩
  · exact ⟨safe12,load12⟩
  · exact ⟨safe13,load13⟩
  · exact ⟨safe14,load14⟩
#print axioms cover11to14
end Short2755.Primary.RootGame.Alias29.Reentry
