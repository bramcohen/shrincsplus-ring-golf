import Uniform2754ReplayCore
import Uniform2754Certified
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Contacts Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 70000

def three (i : Fin 28) := decide (i=16 ∨ i=17 ∨ i=18)

section BaseFits
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem baseFits17w16 : baseFits 16 17 := by
  unfold baseFits
  rw [←Integer.Recover.Load17.B11]
  decide +kernel
theorem baseFits17w32 : baseFits 32 17 := by
  unfold baseFits
  rw [←Integer.Recover.Load17.W32.GK]
  decide +kernel
theorem baseFits17w64 : baseFits 64 17 := by
  unfold baseFits
  rw [←Integer.Recover.Load17.W64.GK]
  decide +kernel
theorem baseFits18w16 : baseFits 16 18 := by
  unfold baseFits
  rw [←Integer.Recover.Load18.B11]
  decide +kernel
theorem baseFits18w32 : baseFits 32 18 := by
  unfold baseFits
  rw [←Integer.Recover.Load18.W32.GK]
  decide +kernel
theorem baseFits18w64 : baseFits 64 18 := by
  unfold baseFits
  rw [←Integer.Recover.Load18.W64.GK]
  decide +kernel
end BaseFits

theorem threeOK (s19 : SizeBundle 19) (v19 : rowOK 18) : replayOK three := by
  intro i hi
  rw [three,decide_eq_true_eq] at hi
  rcases hi with rfl|rfl|rfl
  · refine ⟨checkedSizes17,?_⟩
    intro k
    fin_cases k
    · exact ⟨baseFits17w16, checkedValues17 _⟩
    · exact ⟨baseFits17w32, checkedValues17 _⟩
    · exact ⟨baseFits17w64, checkedValues17 _⟩
  · refine ⟨checkedSizes18,?_⟩
    intro k
    fin_cases k
    · exact ⟨baseFits18w16, checkedValues18 _⟩
    · exact ⟨baseFits18w32, checkedValues18 _⟩
    · exact ⟨baseFits18w64, checkedValues18 _⟩
  · exact ⟨s19,v19⟩

theorem threePrice :
    Uniform2754.scale * (tableCost (replayPrice three false) * 10^6) ≤ 1385175886/10^5 ∧
    Uniform2754.scale * (tableCost (replayPrice three true) * 10^6) ≤ 3107874138/10^5 := by
  decide +kernel

#print axioms threePrice
#print axioms threeOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
