import HeavyMarkerRows2752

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

structure Reference (q : ℕ) (k : Fin 3) (j : ℕ) (l : Timeline) (f : Setting) where
  a : Bucket q
  r : Ticket
  ok : allowed (physical k q) a r
  route : physicalPath k a r j = l
  forced : Fin 11 → Finset (Fin q)
  legal : ∀ z, Meeting.Forced k a r z (f z) (forced z)

namespace Reference
variable (h : Reference q k j l f) (z : Fin 11)

theorem count_eq :
    (l z).fromState.1.val = number k h.a h.r z.val ∧
    (l z).toState.1.val = number k h.a h.r (z.val+1) ∧
    (l z).count.val = arrived k h.a h.r z := by
  simpa only [h.route] using Meeting.counts k h.a h.r z j h.ok

def entering : Fin (l z).fromState.1.val ≃ ↥(Meeting.initial k h.a h.r z) :=
  Meeting.listOfCard _ (h.count_eq z).1.symm

def arriving : Fin ((l z).count.val - compulsory (f z)) ≃
    ↥(Meeting.incoming k h.a h.r z \ h.forced z) :=
  Meeting.listOfCard _ (by
    rw [card_sdiff_of_subset (Meeting.Forced.sub k h.a h.r z _ _ (h.legal z)),
      (h.legal z).size,(h.count_eq z).2.2]
    rfl)

def marked : Fin (compulsory (f z)) ≃ ↥(h.forced z) :=
  Meeting.listOfCard _ (h.legal z).size

def order (p : Orders l f) : Lane (l z) (f z) ≃ ↥(Meeting.labels k h.a h.r z) :=
  Meeting.joinLists (h.entering z)
    (Meeting.joinLists ((p z).trans (h.arriving z)) (h.marked z)
      (sdiff_union_of_subset (Meeting.Forced.sub k h.a h.r z _ _ (h.legal z))).symm
      sdiff_disjoint)
    (Meeting.labels_eq k h.a h.r z) (Meeting.separate k h.a h.r z)

def listing : Listing l f q where
  names p z := (h.order z p).toEmbedding.trans (Function.Embedding.subtype _)
  start p z u := (Meeting.draw k h.a h.r z (h.order z p u)).1

end Reference

end MarkerTerms

#print axioms MarkerTerms.Reference.count_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
