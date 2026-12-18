import Uniform2754ReplayFive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Contacts Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 70000


def six (i : Fin 28) := decide (i=14) || five i

theorem sixOK (sz : SizeBundle 15) (v : rowOK 14)
    (ok : replayOK five) : replayOK six := by
  intro i hi
  rw [six,Bool.or_eq_true,decide_eq_true_eq] at hi
  rcases hi with rfl|h
  · exact ⟨sz,v⟩
  · exact ok i h

theorem sixPrice :
    Uniform2754.scale * (tableCost (replayPrice six false) * 10^6) ≤ 1330422707/10^5 ∧
    Uniform2754.scale * (tableCost (replayPrice six true) * 10^6) ≤ 3107874138/10^5 := by
  decide +kernel

#print axioms sixPrice

def seven (i : Fin 28) := decide (i=20) || six i

theorem sevenOK (sz : SizeBundle 21) (v : rowOK 20)
    (ok : replayOK six) : replayOK seven := by
  intro i hi
  rw [seven,Bool.or_eq_true,decide_eq_true_eq] at hi
  rcases hi with rfl|h
  · exact ⟨sz,v⟩
  · exact ok i h

theorem sevenPrice :
    Uniform2754.scale * (tableCost (replayPrice seven false) * 10^6) ≤ 1314555862/10^5 ∧
    Uniform2754.scale * (tableCost (replayPrice seven true) * 10^6) ≤ 3107874138/10^5 := by
  decide +kernel

#print axioms sevenPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
