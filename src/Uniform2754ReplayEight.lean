import Uniform2754ReplaySeven
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Contacts Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 70000

/-- UNTESTED. Load 14 replayed on top of `seven`. -/
def eight (i : Fin 28) := decide (i=13) || seven i

theorem eightOK (sz : SizeBundle 14) (v : rowOK 13)
    (ok : replayOK seven) : replayOK eight := by
  intro i hi
  rw [eight,Bool.or_eq_true,decide_eq_true_eq] at hi
  rcases hi with rfl|h
  · exact ⟨sz,v⟩
  · exact ok i h

theorem eightPrice :
    Uniform2754.scale * (tableCost (replayPrice eight false) * 10^6) ≤ 1314555862/10^5 ∧
    Uniform2754.scale * (tableCost (replayPrice eight true) * 10^6) ≤ 3107874138/10^5 := by
  decide +kernel

#print axioms eightPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
