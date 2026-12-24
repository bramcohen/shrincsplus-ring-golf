import Uniform2754ReplayEight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Contacts Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 70000

/-- UNTESTED. Load 22 replayed on top of `eight`. -/
def nine (i : Fin 28) := decide (i=21) || eight i

theorem nineOK (sz : SizeBundle 22) (v : rowOK 21)
    (ok : replayOK eight) : replayOK nine := by
  intro i hi
  rw [nine,Bool.or_eq_true,decide_eq_true_eq] at hi
  rcases hi with rfl|h
  · exact ⟨sz,v⟩
  · exact ok i h

theorem ninePrice :
    Uniform2754.scale * (tableCost (replayPrice nine false) * 10^6) ≤ 1290570162/10^5 ∧
    Uniform2754.scale * (tableCost (replayPrice nine true) * 10^6) ≤ 3107874138/10^5 := by
  decide +kernel

#print axioms ninePrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
