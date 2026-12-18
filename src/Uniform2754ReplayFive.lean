import Uniform2754ReplayFour
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Contacts Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 70000

def five (i : Fin 28) := decide (i=19) || four i

theorem fiveOK (s20 : SizeBundle 20) (v20 : rowOK 19)
    (s16 : SizeBundle 16) (v16 : rowOK 15)
    (s19 : SizeBundle 19) (v19 : rowOK 18) : replayOK five := by
  intro i hi
  rw [five,Bool.or_eq_true,decide_eq_true_eq] at hi
  rcases hi with rfl|h
  · exact ⟨s20,v20⟩
  · exact fourOK s16 v16 s19 v19 i h

theorem fivePrice :
    Uniform2754.scale * (tableCost (replayPrice five false) * 10^6) ≤ 1346356143/10^5 ∧
    Uniform2754.scale * (tableCost (replayPrice five true) * 10^6) ≤ 3107874138/10^5 := by
  decide +kernel

#print axioms fivePrice
#print axioms fiveOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
