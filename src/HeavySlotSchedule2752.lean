import HeavySlotChronology2752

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
open NearArc Target
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
variable (e : Enumerated xs) (small : ∀ z ∈ ys, Contacts.Sieve.Small.inside z)
variable (ord : Fin m ≃ ↥(A ∪ R))
variable (M : Fin 11 → Words.Mask) (cs : List (Code X))
variable (I : Uniform2752InteriorBandRates.Inputs) (D : X → ℕ)
open Sequence
open _root_.Uniform2752.Heavy.Middle.Contact (Sinks)

theorem physical_schedule (own : W.Owned)
    (sink : ∀ i ∈ R, (W.layout.atSite i).role.root = none)
    (ok : cs ∈ Donor.Codes.choices W.scheme (W.allMenus free (Paid.masks k l x f y)).reverse)
    (live : (W.activePairs k l N f B T t cs).Nonempty)
    (supply : ∀ A (xs : List Arc) (ys : List Marker), Disjoint A R →
      (xs,ys) ∈ W.choices → front (xs,ys) ∈ cs →
      Passing W k l N f B T t A (W.activePairs k l N f B T t cs) (xs:=xs) (ys:=ys) cs →
      Ground W k l N x f free B h T S v y s d t R near A (W.activePairs k l N f B T t cs)
        (xs:=xs) (ys:=ys) (Paid.masks k l x f y) cs I D ∧
      ∃ (first : Pick xs ys ≃ ↥(W.footprint (xs,ys))) (sinks : Sinks (plan v k l f) N.val ≃ ↥R),
        Ranked W k l N f B T v y d t R A (W.activePairs k l N f B T t cs) D first sinks) :
    Paid.Carry.Schedule k W.layout.first.val l N x f B h T S y t W.scheme W.allowedEdge
      (Ledger.basis I W.layout D) W.edge R (W.accept k l N f B T t) cs near := by
  refine W.schedule k l N x f free B h T S y t (Ledger.basis I W.layout D) R near own sink cs ok live ?_
  rintro A ⟨xs,ys⟩ eq dis choice occ keys _
  obtain ⟨ground,first,sinks,ranked⟩ := supply A xs ys dis choice occ
    ⟨keys,eq,fun p hp => (mem_filter.mp hp).2⟩
  exact physical_chronology W k l N x f free B h T S v y s d t R near A
    (W.activePairs k l N f B T t cs) (Paid.masks k l x f y) cs I D ground first sinks dis occ ranked
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.physical_schedule
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
