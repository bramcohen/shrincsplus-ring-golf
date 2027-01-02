import HeavyWordStop2752
import Alias29ContactsDraw

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {H : Type} (p : Tapes H) (w : Path) (l : H) {s t : ℕ}

theorem nearby (meet : p.pos l s = w.site s) (lo : s ≤ t) (hi : t < s+4) :
    ¬ Far p w t l := by
  have c : Close p w s l 0 := by
    refine ⟨0,by decide,le_rfl,?_⟩
    rw [meet,sub_self]
    rfl
  have d := closeStep p w c
  have e := closeStep p w d
  have f := closeStep p w e
  rcases (show t = s ∨ t = s+1 ∨ t = s+2 ∨ t = s+3 by omega) with rfl|rfl|rfl|rfl
  · exact closeNotFar p w c (by decide)
  · exact closeNotFar p w d (by decide)
  · exact closeNotFar p w e (by decide)
  exact closeNotFar p w f (by decide)

theorem next_iff (meet : p.pos l s = w.site s) (lo : s ≤ t) (hi : t < s+4) :
    p.pos l (t+1) = w.site (t+1) ↔ p.pos l t = w.site t ∧ p.dir l t = w.dir t := by
  rw [p.follows,w.follows]
  constructor
  · intro h
    have a : p.pos l t = w.site t :=
      Classical.byContradiction fun ne => nearby p w l meet lo hi (aliasFar p w ne h)
    rw [a] at h
    exact ⟨a,stepChoice h⟩
  rintro ⟨a,b⟩
  rw [a,b]

#print axioms nearby
#print axioms next_iff
end Meeting
end
end Uniform2752.Heavy.Middle
