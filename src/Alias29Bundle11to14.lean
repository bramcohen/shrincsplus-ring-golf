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
theorem safe11 : SizeBundle 11 := bundleOf Integer.Alias29Check11.sizeAll
#print axioms safe11
theorem safe12 : SizeBundle 12 := bundleOf Integer.Alias29Check12.sizeAll
#print axioms safe12
theorem safe13 : SizeBundle 13 := bundleOf Integer.Alias29Check13.sizeAll
#print axioms safe13
theorem safe14 : SizeBundle 14 := bundleOf Integer.Alias29Check14.sizeAll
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
