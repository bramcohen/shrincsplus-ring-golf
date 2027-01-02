import HeavyMarkerRealize2752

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

open Target.Owners
variable {q : ℕ} {k : Fin 3} {j : ℕ} {l : Timeline} {f : Setting}

variable (a : Bucket q) (r : Ticket) (z : Fin 11)
  (b : Fin 11 → Read.Word) (y : History l f)

theorem recover_mask (k : Fin 3) (o : Lane (l z) (f z) ≃ ↥(Meeting.labels k a r z))
    (hb : Meeting.targetBits r z = b z)
    (h : follows l f b (z:=z) (Meeting.blockRank z r,Meeting.draw k a r z ∘ o) (y z)) :
    common (strict z) (y z).1 (b z) (y z).2 = Meeting.actual k a r z ∧
      survivors (b z) (y z).2 = number k a r (z.val+1) := by
  have target : Meeting.blockRank z r = (y z).1 := h.1
  let g := Meeting.draw k a r z ∘ o
  have tr : Meeting.tracks (b z) g (y z).2 := h.2
  have eq : (y z).2 = fun i => ((g i).1,(g i).2.1,((y z).2 i).2.2) :=
    funext fun i => Prod.ext (tr i).1.symm (Prod.ext (tr i).2.1.symm rfl)
  have h' := Meeting.physical_padded k a r z o (fun i => ((y z).2 i).2.2)
    (by
      change ∀ i, Read.agrees (g i).1 (Meeting.targetBits r z) (g i).2.2 ((y z).2 i).2.2
      rw [hb]
      exact fun i => (tr i).2.2)
  rw [← target,eq,← hb]
  exact h'

end MarkerTerms

#print axioms MarkerTerms.recover_mask
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
