import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowProfile28B7L
import Uniform2754PairedLowProfile28B7H0
import Uniform2754PairedLowProfile28B7H2
import Uniform2754PairedLowProfile28B7H4
import Uniform2754PairedLowProfile28B7W
namespace Alias29.PairLite.Tape.P1.Compact.Profile28B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 750000
theorem checked : Verified 7 28 9 data := by
  have h := Profile17B7.checked
  refine ⟨?_,?_,?_⟩
  · intro k d i
    by_cases hd : d.val < 8
    · simp only [data,if_pos hd]
      exact h.1 k ⟨d.val,hd⟩ i
    have e : d.val = 8 := by omega
    simp only [data,if_neg hd,e]
    exact lowOK k i
  · intro k d i hd hn
    by_cases hh : k.val+d.val≤17
    · simp only [data,if_pos hh]
      exact h.2.1 k ⟨d.val,by omega⟩ i hd hh
    simp only [data,if_neg hh]
    have late : 17<k.val+d.val := by omega
    have allK : k.val=0 ∨ k.val=1 ∨ k.val=2 ∨ k.val=3 ∨ k.val=4 ∨ k.val=5 := by omega
    rcases allK with e|e|e|e|e|e <;> rw [e] at late hn ⊢
    · exact highOK0 ⟨0,by decide⟩ d i late hn
    · exact highOK0 ⟨1,by decide⟩ d i late hn
    · exact highOK2 ⟨0,by decide⟩ d i late hn
    · exact highOK2 ⟨1,by decide⟩ d i late hn
    · exact highOK4 ⟨0,by decide⟩ d i late hn
    · exact highOK4 ⟨1,by decide⟩ d i late hn
  · intro k d i hn
    by_cases hh : k.val+d.val≤17
    · simp only [data,if_pos hh]
      exact h.2.2 ⟨k.val,by omega⟩ ⟨d.val,by omega⟩ i hh
    simp only [data,if_neg hh]
    exact wideOK k d i (by omega) hn
#print axioms checked
theorem at2 : Verified 2 28 9 data := checked
theorem at3 : Verified 3 28 9 data := checked
theorem at4 : Verified 4 28 9 data := checked
theorem at5 : Verified 5 28 9 data := checked
theorem at6 : Verified 6 28 9 data := checked

end Alias29.PairLite.Tape.P1.Compact.Profile28B7
