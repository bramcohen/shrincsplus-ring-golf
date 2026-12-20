import Uniform2754HighSourceOrderedEventOrdDrawScale

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (b : Fin 11)

/-- A slice can fix the path and any digits strictly before the block.
It need not constrain or reveal the current word. -/
def targetPast (x y : Ticket) : Prop :=
  Event.path k y = Event.path k x ∧
  ∀ t < 4*b.val, Event.digits y t = Event.digits x t

theorem past_exchange (x : Ticket) (u : WordIndex b) :
    targetPast k b x (writeWord b x u) :=
  ⟨word_path_eq k (writeWord b x u) x (by simp only [writeWord]),
   fun t ht => earlier_digit b x u t ht⟩

theorem past_stable (x : Ticket) : freeWord b (targetPast k b x) := by
  intro y u
  obtain ⟨hp,hd⟩ := past_exchange k b y u
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨hp.symm.trans ha,fun t ht => (hd t ht).symm.trans (hb t ht)⟩
  rintro ⟨ha,hb⟩
  exact ⟨hp.trans ha,fun t ht => (hd t ht).trans (hb t ht)⟩

theorem past_log {x w : Ticket} (h : targetPast k b x w)
    (H : Ticket → Prop) (z y : Ticket) :
    sameLog k w H z (4*b.val) y ↔ sameLog k x H z (4*b.val) y := by
  have hr : ∀ t < 4*b.val, ∀ r, resolves k w r t ↔ resolves k x r t := by
    intro t ht r
    simp only [resolves,h.1,h.2 t ht]
  have he : ∀ r t, onS k w r t ↔ onS k x r t := by
    intro r t
    simp only [onS,h.1]
  unfold sameLog
  simp only [he]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [hr t ht,hr t ht]

#print axioms past_stable
#print axioms past_log
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
