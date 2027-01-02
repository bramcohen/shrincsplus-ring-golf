import ShrinkExactRows2752
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile28B9
namespace Alias29.PairLite.Tape.P1.Compact.Profile28B9
open FastRows
set_option exponentiation.threshold 750000
set_option maxHeartbeats 400000000
set_option maxRecDepth 66000
section
theorem highOK4 : ∀ (k : Fin 2) (d : Fin 29) (i : Bool),
    17 < k.val+4+d.val → k.val+4+d.val ≤ 28 →
    coversMatrix 16 9 (k.val+4) d.val i (high (k.val+4) d.val i).1
      (high (k.val+4) d.val i).2 = true := by decide +kernel
#print axioms highOK4
end

section
theorem highOK2 : ∀ (k : Fin 2) (d : Fin 29) (i : Bool),
    17 < k.val+2+d.val → k.val+2+d.val ≤ 28 →
    coversMatrix 16 9 (k.val+2) d.val i (high (k.val+2) d.val i).1
      (high (k.val+2) d.val i).2 = true := by decide +kernel
#print axioms highOK2
end

section
theorem highOK0 : ∀ (k : Fin 2) (d : Fin 29) (i : Bool),
    17 < k.val+0+d.val → k.val+0+d.val ≤ 28 →
    coversMatrix 16 9 (k.val+0) d.val i (high (k.val+0) d.val i).1
      (high (k.val+0) d.val i).2 = true := by decide +kernel
#print axioms highOK0
end

theorem checked : Verified 9 28 9 data := by
  apply exactData_extend high Profile17B9.checked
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

end Alias29.PairLite.Tape.P1.Compact.Profile28B9
