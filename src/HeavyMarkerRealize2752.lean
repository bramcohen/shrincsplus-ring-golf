import HeavyMarkerSites2752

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

namespace Reference
variable (h : Reference q k j l f) (z : Fin 11) (p : Orders l f)

open GuardPower.Exchange

structure OnTapes (A : Fin q → Tape k) (x : Core k) : Prop where
  helper : ∀ i, (Reentry.draw k (h.a i)).1 = (A i).1
  target : (Reentry.draw k h.r).1 = x

variable {A : Fin q → Tape k} {x : Core k} (H : h.OnTapes A x)
  {u : Trials (Fin q)} {p' : Rest k q}

def cores (A : Fin q → Tape k) (x : Core k) : All (Fin q) → Core k :=
  Sum.elim (fun _ => x) (fun i => (A i).1)

theorem same_of_core (H : h.OnTapes A x) (ha : (drawAll k _ u).1 = cores A x) :
    h.Same (unpack q u).1 (unpack q u).2 :=
  ⟨fun i => (H.helper i).trans (congrFun ha (.inr i)).symm,
    H.target.trans (congrFun ha (.inl ())).symm⟩

def word (k : Fin 3) (x : Core k) (z : Fin 11) :=
  Meeting.bits (routeOf k x).dir (4*z.val)

theorem word_eq (ha : (drawAll k _ u).1 = cores A x) :
    Meeting.targetBits (unpack q u).2 z = word k x z := by
  have e : (Reentry.draw k (unpack q u).2).1 = x := congrFun ha (.inl ())
  funext i
  unfold Meeting.targetBits word Meeting.bits
  rw [← e,sameDir k _ _ (by omega)]

theorem view_eq (H : h.OnTapes A x) (ha : (drawAll k _ u).1 = cores A x)
    (hy : (drawAll k _ u).2.1 = p'.1) :
    view l f k A (h.listing.names p) (h.listing.start p) p' z =
      (Meeting.blockRank z (unpack q u).2,
       Meeting.draw k (unpack q u).1 (unpack q u).2 z ∘
        h.moved z p (h.same_of_core H ha)) := by
  refine Prod.ext (congrFun (congrFun hy.symm z) (.inl ())) ?_
  funext i
  refine Prod.ext (h.start_same z p (h.same_of_core H ha) i).symm
    (Prod.ext (congrFun (congrFun hy.symm z) (.inr (h.listing.names p z i))) ?_)
  funext t
  let d := h.listing.names p z i
  have e : (Reentry.draw k (u (.inr d))).1 = (A d).1 := congrFun ha (.inr d)
  change direction k (A d) (4*z.val+t.val) = Event.turn (u (.inr d)) (4*z.val+t.val)
  rw [direction,if_neg (by omega),← e,sameDir k _ _ (by omega)]

end Reference

end MarkerTerms

#print axioms MarkerTerms.Reference.same_of_core
#print axioms MarkerTerms.Reference.word_eq
#print axioms MarkerTerms.Reference.view_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
