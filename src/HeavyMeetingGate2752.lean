import HeavyMeetingFeasible2752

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
open Reentry.MiddleBand
open _root_.Uniform2752.Spill (hits)
variable (j : ℕ)
def blocked := ¬ Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) j

theorem blocked_miss (h : blocked k a r j) : centralMiss k a r j := by
  intro l eq
  have dir : (Event.path k (a l)).dir j = (Event.path k r).dir j := by
    by_contra ne
    have flip : (Event.path k (a l)).dir j = !(Event.path k r).dir j := by
      cases e : (Event.path k (a l)).dir j <;> cases f : (Event.path k r).dir j <;>
        simp [e,f] at ne ⊢
    refine h (.inl ⟨l,?_⟩)
    change (Event.path k (a l)).site (j+1) = Sibling (Event.path k r) j
    rw [Path.follows,eq,flip]
    rfl
  refine ⟨dir,lt_of_not_ge fun ge => h (.inr ⟨l,?_,ge⟩)⟩
  change step ((Event.path k (a l)).site j) (!(Event.path k (a l)).dir j) =
    Sibling (Event.path k r) j
  rw [eq,dir]
  rfl

theorem actual_at (h : blocked k a r j) (i : Fin 4) (e : WordTariff.time z i = j) :
    i ∈ actual k a r z := by
  subst j
  exact mem_filter.mpr ⟨mem_univ _,blocked_miss k a r _ h⟩

#print axioms blocked_miss
#print axioms actual_at
end Meeting
end
end Uniform2752.Heavy.Middle
