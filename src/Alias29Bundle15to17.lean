import Alias29SafetyBundle
import Alias29Check15H
import Alias29Check15I
import Alias29Check16H
import Alias29Check16I
import Alias29Check17H
import Alias29Check17I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe15 : SizeBundle 15 := bundleOf Integer.Alias29Check15.sizeAll
#print axioms safe15
theorem safe16 : SizeBundle 16 := bundleOf Integer.Alias29Check16.sizeAll
#print axioms safe16
theorem safe17 : SizeBundle 17 := bundleOf Integer.Alias29Check17.sizeAll
#print axioms safe17
theorem cover15to17 (i : Fin 28) (h : 15 ≤ i.val+1 ∧ i.val+1 ≤ 17) :
    SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i := by
  rcases i with ⟨i,e⟩
  simp only at h
  have hl : 14 ≤ i := by omega
  have hh : i ≤ 16 := by omega
  interval_cases i
  · exact ⟨safe15,load15⟩
  · exact ⟨safe16,load16⟩
  · exact ⟨safe17,load17⟩
#print axioms cover15to17
end Short2755.Primary.RootGame.Alias29.Reentry
