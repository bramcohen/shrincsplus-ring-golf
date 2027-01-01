import HeavyRunSpan2752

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

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (W : Book X) (k : Fin 3) (l : Timeline) (N : Fin 5) (x : Core k)
  (f free : Setting) (B : Finset (Index k l N q))
  (h : ↥B → Reference q k W.layout.first.val l f) (T : Finset (↥B × Orders l f))
  (S : Finset (Fin q)) (v : Data) (y : History l f)
  (s : Source q) (d : Fin N.val → ↥shifts) (t : ↥T → Trials (Fin q))

variable (b : X → ℚ) (R : Finset X) (near : Bool)

open Paid.Recovery
open Paid.Carry
open Visits
variable (A : Finset X) {m : ℕ} (J : Finset ↥T) (names : ↥T → Fin m → Fin q)
  (u : Log.Budget W.allowedEdge b W.edge R A (J.image names))
  (tested : (Fin m → Fin q) → Fin q → Bool)
  (release : ↥T → Fin m → ℕ) (start : ↥T → Fin q → ℕ)
namespace Run
variable (data : Rows k W.layout.first.val l N x f B h T S v y s d t)
variable {xs : List Arc} {ys : List Marker} (pos : Positions l N f xs ys m)
  (read : Decodes k W.layout.first.val l N f B h T J names pos)
  (mark : Option (Fin m))
variable (slots : Slots W k l N f B h T y t b R near A J names u pos mark)

include data read slots in
theorem required : W.Required k l N x f B h T S y t b R near A J names u
    (finish W k l N f B T t b R A J names u pos mark) (fun p i => endAt (center k (t p) i) 0) := by
  constructor
  · exact reserve W k l N x f B h T S v y s d t b R A J names u _ data
      (arrivals W k l N x f B h T S v y s d t b R near A J names u data pos read mark slots)
  intro p hp hn
  obtain ⟨w,mk,bonus⟩ := slots.bonus hn p hp
  refine ⟨names p w,u.date w,.inr ⟨w,rfl,le_rfl,?_⟩,bonus⟩
  rw [finish,if_pos (show enabled l N f pos mark w from Or.inl mk)]
  exact (spec _ _ (slots.early w mk)).1

include data read slots in
theorem record (pl : Placement k W.layout.first.val l N f B h T J names pos)
    (loc : W.Located k l N f B T t b R A J names u)
    (gap : ∀ p ∈ J, ∀ i v w, Next (names p) i v w →
      Gap k u (names p) (tapes k l N f B T p i)
        (finish W k l N f B T t b R A J names u pos mark p v) w)
    (entry : ∀ p ∈ J, ∀ i ∈ S, ∀ w, First (names p) i w →
      Gap k u (names p) (tapes k l N f B T p i) (endAt (center k (t p) i) 0) w)
    (width : u.width = Event.width k) :
    W.Chronology k l N x f B h T S y t b R near A (xs,ys) J := by
  refine W.record_intervals k l N x f B h T S v y s d t b R near A J names u _ _
    (xs,ys) pos data read pl loc ?_
    (required W k l N x f B h T S v y s d t b R near A J names u data pos read mark slots)
    width
  refine ⟨live_span W k l N x f B h T S v y s d t b R near A J names u data pos read mark slots,
    ?_,gap,entry⟩
  exact fun p _ i _ => central_span W k l N x f B h T S v y s d t J names data p i 0
    (Nat.zero_le _)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.required
#print axioms MarkerTerms.Menus.Book.Run.record
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
