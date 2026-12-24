import Uniform2754ReplayNine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Contacts Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 70000

/-- UNTESTED. Load 23 replayed on top of `nine`. -/
def ten (i : Fin 28) := decide (i=22) || nine i

theorem tenOK (sz : SizeBundle 23) (v : rowOK 22)
    (ok : replayOK nine) : replayOK ten := by
  intro i hi
  rw [ten,Bool.or_eq_true,decide_eq_true_eq] at hi
  rcases hi with rfl|h
  · exact ⟨sz,v⟩
  · exact ok i h

theorem tenPrice :
    Uniform2754.scale * (tableCost (replayPrice ten false) * 10^6) ≤ 1281644148/10^5 ∧
    Uniform2754.scale * (tableCost (replayPrice ten true) * 10^6) ≤ 3107874138/10^5 := by
  decide +kernel

#print axioms tenPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
