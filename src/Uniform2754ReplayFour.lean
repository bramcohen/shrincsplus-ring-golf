import Uniform2754ReplayThree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Contacts Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 70000

def four (i : Fin 28) := decide (i=15) || three i

theorem fourOK (s16 : SizeBundle 16) (v16 : rowOK 15)
    (s19 : SizeBundle 19) (v19 : rowOK 18) : replayOK four := by
  intro i hi
  rw [four,Bool.or_eq_true,decide_eq_true_eq] at hi
  rcases hi with rfl|h
  · exact ⟨s16,v16⟩
  · exact threeOK s19 v19 i h

theorem fourPrice :
    Uniform2754.scale * (tableCost (replayPrice four false) * 10^6) ≤ 1365559566/10^5 ∧
    Uniform2754.scale * (tableCost (replayPrice four true) * 10^6) ≤ 3107874138/10^5 := by
  decide +kernel

#print axioms fourPrice
#print axioms fourOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
