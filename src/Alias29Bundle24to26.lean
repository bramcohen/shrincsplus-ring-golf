import Alias29SafetyBundle
import Alias29Check24H
import Alias29Check24I
import Alias29Check25H
import Alias29Check25I
import Alias29Check26H
import Alias29Check26I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe24 : SizeBundle 24 := by
  constructor
  · exact Integer.Alias29Check24.size1u16
  · exact Integer.Alias29Check24.size2u16
  · exact Integer.Alias29Check24.size3u16
  · exact Integer.Alias29Check24.size4u16
  · exact Integer.Alias29Check24.size5u16
  · exact Integer.Alias29Check24.size6u16
  · exact Integer.Alias29Check24.size7u16
  · exact Integer.Alias29Check24.size8u16
  · exact Integer.Alias29Check24.size9u16
  · exact Integer.Alias29Check24.size10u16
  · exact Integer.Alias29Check24.size10u32
  · exact Integer.Alias29Check24.size10u64
#print axioms safe24
theorem safe25 : SizeBundle 25 := by
  constructor
  · exact Integer.Alias29Check25.size1u16
  · exact Integer.Alias29Check25.size2u16
  · exact Integer.Alias29Check25.size3u16
  · exact Integer.Alias29Check25.size4u16
  · exact Integer.Alias29Check25.size5u16
  · exact Integer.Alias29Check25.size6u16
  · exact Integer.Alias29Check25.size7u16
  · exact Integer.Alias29Check25.size8u16
  · exact Integer.Alias29Check25.size9u16
  · exact Integer.Alias29Check25.size10u16
  · exact Integer.Alias29Check25.size10u32
  · exact Integer.Alias29Check25.size10u64
#print axioms safe25
theorem safe26 : SizeBundle 26 := by
  constructor
  · exact Integer.Alias29Check26.size1u16
  · exact Integer.Alias29Check26.size2u16
  · exact Integer.Alias29Check26.size3u16
  · exact Integer.Alias29Check26.size4u16
  · exact Integer.Alias29Check26.size5u16
  · exact Integer.Alias29Check26.size6u16
  · exact Integer.Alias29Check26.size7u16
  · exact Integer.Alias29Check26.size8u16
  · exact Integer.Alias29Check26.size9u16
  · exact Integer.Alias29Check26.size10u16
  · exact Integer.Alias29Check26.size10u32
  · exact Integer.Alias29Check26.size10u64
#print axioms safe26
theorem cover24to26 (i : Fin 28) (h : 24 ≤ i.val+1 ∧ i.val+1 ≤ 26) :
    SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i := by
  rcases i with ⟨i,e⟩
  simp only at h
  have hl : 23 ≤ i := by omega
  have hh : i ≤ 25 := by omega
  interval_cases i
  · exact ⟨safe24,load24⟩
  · exact ⟨safe25,load25⟩
  · exact ⟨safe26,load26⟩
#print axioms cover24to26
end Short2755.Primary.RootGame.Alias29.Reentry
