import Alias29PinAllFree
import Alias29PinAllSubset
import Alias29ContactsEnvelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks
set_option maxHeartbeats 1100000
set_option maxRecDepth 7100
variable {a w : Path} {r : Run} {b c : Column}
theorem endLive (m : Models8 a w r) : (r.atSlot 7).live=true ↔ a.site 44=w.site 44 := by
  rw [←m.2 7 (by decide),carry,sameCenter]
theorem endEffect (m : Models8 a w r)
    (h : Affects (realize (a.site 44) c) (realize (w.site 44) b)) :
    ((r.atSlot 7).live=true ∨ r=.dark) ∧
    (if (r.atSlot 7).live then a.site 44=w.site 44 else a.site 44 ∈ regions (w.site 44)) := by
  by_cases e : a.site 44=w.site 44
  · have z := (endLive m).mpr e
    exact ⟨.inl z,by rw [if_pos z]; exact e⟩
  have z := mt (endLive m).mp e
  rw [if_neg z]
  exact ⟨.inr (silent8 m (allQuiet h e)),loc e (touchSupport (affectsTouch h))⟩
#print axioms endEffect
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
