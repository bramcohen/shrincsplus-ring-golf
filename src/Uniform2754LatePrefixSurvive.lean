import Uniform2754LatePrefixUses
import Uniform2754LatePrefixTurns

/-! Identify the survivor set by the fresh directions, and split the
next active set into survivors and the two sorts of possible joins. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

def survivors (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  (active k x y tr t).filter fun i => Event.turn (y i) t = Event.turn x t

def joins (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (t : ℕ) (S : Finset (Fin n)) :=
  S.filter fun i => central k x y i (t+1)

theorem keep_iff (h : central k x y i t) :
    central k x y i (t+1) ↔ Event.turn (y i) t = Event.turn x t := by
  unfold central at h ⊢
  rw [Path.follows,Path.follows,h]
  exact ⟨stepChoice,fun e => congrArg (Alias29.step _) e⟩

theorem survivor_iff : i ∈ survivors k x y tr t ↔
    i ∈ active k x y tr t ∧ central k x y i (t+1) := by
  rw [survivors,mem_filter]
  exact and_congr_right fun e => (keep_iff (mem_active.mp e).2).symm

theorem survivors_eq : survivors k x y tr t = active k x y tr t ↔ stays k x y tr t := by
  constructor
  · intro eq i mem
    exact (survivor_iff.mp (eq.symm ▸ mem)).2
  · intro h
    ext i
    rw [survivor_iff]
    exact ⟨And.left,fun e => ⟨e,h i e⟩⟩

theorem survivors_card : (survivors k x y tr t).card = (active k x y tr t).card ↔
    stays k x y tr t := by
  rw [←survivors_eq]
  exact ⟨fun e => eq_of_subset_of_card_le (filter_subset _ _) e.ge,fun e => congrArg card e⟩

theorem next_union (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :
    active k x y tr (t+1) =
      survivors k x y tr t ∪ joins k x y t (singles tr t) ∪ joins k x y t (waiting tr t) := by
  ext i
  rw [active_next,touched,busy,mem_union,mem_union,mem_union,mem_union,survivor_iff,
    joins,joins,mem_filter,mem_filter]
  tauto

#print axioms next_union
#print axioms survivors_card
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
