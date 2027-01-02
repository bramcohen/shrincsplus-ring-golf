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
theorem safe18 : SizeBundle 18 := bundleOf Integer.Alias29Check18.sizeAll
#print axioms safe18
theorem safe19 : SizeBundle 19 := bundleOf Integer.Alias29Check19.sizeAll
#print axioms safe19
theorem safe20 : SizeBundle 20 := bundleOf Integer.Alias29Check20.sizeAll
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
