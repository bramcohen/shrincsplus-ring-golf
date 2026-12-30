import HeavyMeetingCount2752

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

theorem padded {R : Type} (below : R → R → Fin 4 → Bool) (y : R) (b : Word)
    (x : L → Draw R) (v : L → Word) (h : ∀ j, agrees (x j).1 b (x j).2.2 (v j)) :
    let f : L → Draw R := fun j => ((x j).1,(x j).2.1,v j)
    common below y b f = common below y b x ∧ survivors b f = survivors b x := by
  dsimp only
  constructor
  · ext i
    simp only [common,mem_filter,mask,whenExit,fun j => same_exit (h j)]
  simp only [survivors,whenExit,fun j => same_exit (h j)]

theorem physical_padded (v : L → Word)
    (h : ∀ j, agrees (draw k a r z (e j)).1 (bits (Event.turn r) (4*z.val))
      (draw k a r z (e j)).2.2 (v j)) :
    let f : L → Draw (Fin (radix z.val)) :=
      fun j => ((draw k a r z (e j)).1,(draw k a r z (e j)).2.1,v j)
    common (strict z) (blockRank z r) (bits (Event.turn r) (4*z.val)) f = actual k a r z ∧
      survivors (bits (Event.turn r) (4*z.val)) f = number k a r (z.val+1) := by
  have eq := padded (strict z) (blockRank z r) (bits (Event.turn r) (4*z.val))
    (draw k a r z ∘ e) v h
  exact ⟨eq.1.trans (common_eq k a r z e),eq.2.trans (survivor_count k a r z e)⟩

#print axioms padded
#print axioms physical_padded
end Meeting
end
end Uniform2752.Heavy.Middle
