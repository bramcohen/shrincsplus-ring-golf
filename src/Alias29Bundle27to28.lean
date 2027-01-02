import Alias29SafetyBundle
import Alias29Check27H
import Alias29Check27I
import Alias29Check28H
import Alias29Check28I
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
theorem safe28 : SizeBundle 28 := by
  constructor
  · exact Integer.Alias29Check28.size1u16
  · exact Integer.Alias29Check28.size2u16
  · exact Integer.Alias29Check28.size3u16
  · exact Integer.Alias29Check28.size4u16
  · exact Integer.Alias29Check28.size5u16
  · exact Integer.Alias29Check28.size6u16
  · exact Integer.Alias29Check28.size7u16
  · exact Integer.Alias29Check28.size8u16
  · exact Integer.Alias29Check28.size9u16
  · exact Integer.Alias29Check28.size10u16
  · exact Integer.Alias29Check28.size10u32
  · exact Integer.Alias29Check28.size10u64
#print axioms safe28
theorem cover27to28 (i : Fin 28) (h : 27 ≤ i.val+1 ∧ i.val+1 ≤ 28) :
    SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i := by
  rcases i with ⟨i,e⟩
  simp only at h
  have hl : 26 ≤ i := by omega
  have hh : i ≤ 27 := by omega
  interval_cases i
  · exact ⟨safe27,load27⟩
  · exact ⟨safe28,load28⟩
#print axioms cover27to28
end Short2755.Primary.RootGame.Alias29.Reentry
