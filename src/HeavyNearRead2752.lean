import HeavyOwnerCover2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

variable (a : Bucket q) (r : Ticket) (z : Fin 11) (i : Fin q)
  (b : Read.Word) (d : Draw (Fin (radix z.val)))

def Observed :=
  Meeting.first (Event.tapes k a) (Event.path k r) i (4*z.val) d.1 ∧
  Meeting.bits (Event.turn r) (4*z.val) = b ∧
  Read.agrees d.1 b d.2.2 (Meeting.bits (Event.turn (a i)) (4*z.val))

theorem observed_of_draw (u : ↥(Meeting.labels k a r z))
    (hb : Meeting.bits (Event.turn r) (4*z.val) = b)
    (start : (Meeting.draw k a r z u).1 = d.1)
    (agree : Read.agrees (Meeting.draw k a r z u).1 b (Meeting.draw k a r z u).2.2 d.2.2) :
    Observed k a r z u.val b d := by
  refine ⟨?_,hb,?_⟩
  · rw [← start]
    exact Meeting.start_first _ _ _ u
  change Read.agrees d.1 b d.2.2 (Meeting.draw k a r z u).2.2
  rw [← start]
  intro j hj
  rw [← Read.reads_eq agree] at hj
  exact (agree j hj).symm

theorem central (h : Observed k a r z i b d)
    (j : Fin 4) (hj : j ∈ Read.reads d.1 b d.2.2) :
    (Event.path k (a i)).site (4*z.val+j.val) = (Event.path k r).site (4*z.val+j.val) ∧
    Event.turn (a i) (4*z.val+j.val) = d.2.2 j := by
  refine ⟨?_,(h.2.2 j hj).symm⟩
  apply (Meeting.interval_iff _ _ _ _ _ h.1 j.val (by omega)).mpr
  change d.1.val ≤ j.val ∧ j.val ≤
    Read.stop d.1 (Meeting.bits (Event.turn r) (4*z.val))
      (Meeting.bits (Event.turn (a i)) (4*z.val))
  rw [h.2.1,← Read.stop_eq h.2.2]
  exact (mem_filter.mp hj).2

theorem entry_bit (h : Observed k a r z i b d) (j : Fin 4) (hj : d.1 = enter j) :
    a i ∈ arrival k r (4*z.val+j.val) ∧
      Event.turn (a i) (4*z.val+j.val) = !(b j) := by
  have h1 := h.1.1
  have ne := h.1.2 j.val (by rw [hj,enter,Fin.val_succ]; omega)
  rw [hj,enter,Fin.val_succ,← Nat.add_assoc] at h1
  change (Event.path k (a i)).site (4*z.val+j.val+1) =
    (Event.path k r).site (4*z.val+j.val+1) at h1
  refine ⟨mem_filter.mpr ⟨mem_univ _,ne,h1⟩,?_⟩
  rw [Path.follows,Path.follows] at h1
  rw [← h.2.1]
  exact (requiredSource ne h1).2

end Target.Owners

#print axioms Target.Owners.observed_of_draw
#print axioms Target.Owners.central
#print axioms Target.Owners.entry_bit
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
