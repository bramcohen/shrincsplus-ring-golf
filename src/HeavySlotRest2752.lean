import HeavySlotChoose2752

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
variable (ord : Fin m ≃ ↥(A ∪ R))
open Sequence
variable (cs : List (Code X))

structure Design : Prop where
  inject : Function.Injective (designated l N f pos)
  sink : ∀ w, (ord w).val ∈ R → ∃ a, designated l N f pos a = w
  first : ∀ w, (ord w).val ∈ W.footprint (xs,ys) → ∃ a, pos.marker a = w
  dates : EntryDates W l N f y R A pos ord
  role : ∀ z i, ∃ a, (W.layout.atSite (ord (pos.entry z i)).val).role = .arrival a
  guard : ∀ i, (W.layout.atSite (ord (pos.guard i)).val).role = .guard

structure Passing : Prop where
  key_eq : ∀ p ∈ J, key p.val.1.val.2.2 = (xs,ys)
  collected : collect W.scheme W.allowedEdge cs = some A
  pass : ∀ p ∈ J, accepts (W.accept k l N f B T t p) cs

variable (ds : Design W l N f y R A pos ord)
  (rows : Passing W k l N f B T t A J (xs:=xs) (ys:=ys) cs)
include ds rows in
theorem outside (p : ↥T) (hp : p ∈ J) (w : Fin m)
    (no : ∀ a, designated l N f pos a ≠ w) :
    ∃ i, Hits W k l N f B T t R A ord p w i := by
  have ha : (ord w).val ∈ A := by
    rcases mem_union.mp (ord w).property with h|h
    · exact h
    obtain ⟨a,e⟩ := ds.sink w h
    exact False.elim (no a e)
  apply occupant W k (unpack q (t p)).1 p.val.1.val.2.2 cs A rows.collected
    (rows.pass p hp) _ ha
  rw [rows.key_eq p hp]
  intro inside
  obtain ⟨a,e⟩ := ds.first w inside
  exact no (.inl a) e
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.outside
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
