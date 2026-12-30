import HeavyRecordGrouped2752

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

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Paid
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (k : Fin 3) (j : ℕ)

namespace Carry
open _root_.Uniform2752.Spill (hits)

theorem endpoint (a : Bucket q) (r : Ticket) (z : Fin 11) (i : Fin q)
    (b : Read.Word) (d : Draw (Fin (radix z.val))) (obs : Observed k a r z i b d) :
    Meeting.ends k a r z i ↔ 4 ≤ Read.stop d.1 b d.2.2 := by
  refine (Meeting.interval_iff _ _ _ _ _ obs.1 4 le_rfl).trans ?_
  change (d.1.val ≤ 4 ∧ 4 ≤
    Read.stop d.1 (Meeting.bits (Event.turn r) (4*z.val))
      (Meeting.bits (Event.turn (a i)) (4*z.val))) ↔ _
  rw [obs.2.1,← Read.stop_eq obs.2.2,and_iff_right (by omega : d.1.val ≤ 4)]

variable {l : Timeline} {f : Setting} (h : Reference q k j l f) (p : Orders l f)
  (z : Fin 11)

def survives (b : Read.Word) (y : History l f) (u : Lane (l z) (f z)) :=
  4 ≤ Read.stop ((y z).2 u).1 b ((y z).2 u).2.2

theorem next_iff (w : Fin 11) (hw : w.val = z.val+1) (i : Fin q) :
    i ∈ Meeting.initial k h.a h.r w ↔
      ∃ u, h.listing.names p z u = i ∧ Meeting.ends k h.a h.r z (h.listing.names p z u) := by
  simp only [Meeting.initial,hits,visit,mem_filter,mem_univ,true_and,
    show 4*w.val = 4*z.val+4 by omega]
  constructor
  · intro hi
    have hy : i ∈ Meeting.labels k h.a h.r z :=
      Meeting.present (Event.tapes k h.a) (Event.path k h.r) (4*z.val) (l:=i) (i:=4) le_rfl hi
    obtain ⟨u,hu⟩ := (h.order z p).surjective ⟨i,hy⟩
    have eq : h.listing.names p z u = i := congrArg Subtype.val hu
    exact ⟨u,eq,by rw [eq]; exact hi⟩
  rintro ⟨u,rfl,hu⟩
  exact hu
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.endpoint
#print axioms MarkerTerms.Paid.Carry.next_iff
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
