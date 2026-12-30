import HeavyMeetingDraw2752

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

open Paths Reentry.LargePort.MiddleBook
attribute [local irreducible] Finset.univ
variable {q : ℕ} (k : Fin 3) (a : Fin q → Ticket) (r : Ticket) (z : Fin 11)
variable {L : Type} [Fintype L] (e : L ≃ ↥(labels k a r z))

def actual := univ.filter fun i : Fin 4 => centralMiss k a r (4*z.val+i.val)

theorem common_eq :
    common (strict z) (blockRank z r) (bits (Event.turn r) (4*z.val))
      (draw k a r z ∘ e) = actual k a r z := by
  ext i
  simp only [common,actual,mem_filter,mem_univ,true_and,Function.comp_apply,draw_iff]
  constructor
  · intro h l hl
    have mem : l ∈ labels k a r z :=
      present (Event.tapes k a) (Event.path k r) (4*z.val) (l:=l) (i:=i.val) (by omega) hl
    have u := h (e.symm ⟨l,mem⟩)
    rw [e.apply_symm_apply] at u
    exact u hl
  exact fun h j => h (e j).val

#print axioms common_eq
end Meeting
end
end Uniform2752.Heavy.Middle
