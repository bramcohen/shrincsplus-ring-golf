import ShrinkExactRows2752
import Uniform2754PairedLowProfile17B9OKClosed2752
import Uniform2754PairedLowProfile28B9H0Closed2752
import Uniform2754PairedLowProfile28B9H2Closed2752
import Uniform2754PairedLowProfile28B9H4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.ClosedProfile28B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 750000
theorem checked : Verified 9 28 9 data := by
  apply exactData_extend high ClosedProfile17B9.checked
  intro k d i late hn
  have allK : k.val=0 ∨ k.val=1 ∨ k.val=2 ∨ k.val=3 ∨ k.val=4 ∨ k.val=5 := by omega
  rcases allK with e|e|e|e|e|e <;> rw [e] at late hn ⊢
  · exact highOK0 ⟨0,by decide⟩ d i late hn
  · exact highOK0 ⟨1,by decide⟩ d i late hn
  · exact highOK2 ⟨0,by decide⟩ d i late hn
  · exact highOK2 ⟨1,by decide⟩ d i late hn
  · exact highOK4 ⟨0,by decide⟩ d i late hn
  · exact highOK4 ⟨1,by decide⟩ d i late hn
#print axioms checked
theorem at8 : Verified 8 28 9 data := checked
#print axioms at8
theorem at10 : Verified 10 28 9 data := checked
#print axioms at10

end Alias29.PairLite.Tape.P1.Compact.ClosedProfile28B9
