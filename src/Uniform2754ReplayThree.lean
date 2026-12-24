import Uniform2754ReplayCore
import Uniform2754Certified
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Contacts Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 70000

def three (i : Fin 28) := decide (i=16 ∨ i=17 ∨ i=18)

theorem threeOK (s19 : SizeBundle 19) (v19 : rowOK 18) : replayOK three := by
  intro i hi
  rw [three,decide_eq_true_eq] at hi
  rcases hi with rfl|rfl|rfl
  · refine ⟨checkedSizes17,?_⟩
    intro k
    fin_cases k <;> exact checkedValues17 _
  · refine ⟨checkedSizes18,?_⟩
    intro k
    fin_cases k <;> exact checkedValues18 _
  · exact ⟨s19,v19⟩

theorem threePrice :
    Uniform2754.scale * (tableCost (replayPrice three false) * 10^6) ≤ 1385175886/10^5 ∧
    Uniform2754.scale * (tableCost (replayPrice three true) * 10^6) ≤ 3107874138/10^5 := by
  decide +kernel

#print axioms threePrice
#print axioms threeOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
