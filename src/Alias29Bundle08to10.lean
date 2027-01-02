import Alias29SafetyBundle
import Alias29Check08H
import Alias29Check08I
import Alias29Check09H
import Alias29Check09I
import Alias29Check10H
import Alias29Check10I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe08 : SizeBundle 8 := bundleOf Integer.Alias29Check08.sizeAll
#print axioms safe08
theorem safe09 : SizeBundle 9 := bundleOf Integer.Alias29Check09.sizeAll
#print axioms safe09
theorem safe10 : SizeBundle 10 := bundleOf Integer.Alias29Check10.sizeAll
#print axioms safe10
theorem cover08to10 (i : Fin 28) (h : 8 ≤ i.val+1 ∧ i.val+1 ≤ 10) :
    SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i := by
  rcases i with ⟨i,e⟩
  simp only at h
  have hl : 7 ≤ i := by omega
  have hh : i ≤ 9 := by omega
  interval_cases i
  · exact ⟨safe08,load08⟩
  · exact ⟨safe09,load09⟩
  · exact ⟨safe10,load10⟩
#print axioms cover08to10
end Short2755.Primary.RootGame.Alias29.Reentry
