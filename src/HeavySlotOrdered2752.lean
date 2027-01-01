import HeavySlotTies2752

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
variable (g : Ground W k l N x f free B h T S v y s d t R near A J (xs:=xs) (ys:=ys) M cs I D)
variable (ds : Design W l N f y R A pos ord)
  (roles : FirstRoles W l N f R A pos ord)
  (pins : ∀ p ∈ J, Pins W k l N f B T t R A pos ord p)

include g ds roles pins in
theorem ordered_chronology (sorted : Ordered W D (A ∪ R) ord)
    (classes_ok : Classes W l N f R A pos D ord)
    (guard : ∀ p ∈ J, ∀ i, (W.layout.atSite (ord (pos.guard i)).val).point =
      (Event.path k (unpack q (t p)).2).site 44 + (d i).val) :
    W.Chronology k l N x f B h T S y t (Ledger.basis I W.layout D) R near A (xs,ys) J := by
  have real := fun p hp w => g.real p hp _ (ord w).property
  obtain ⟨fn,decoded,hits⟩ := names_exist W k l N x f B h T S v y s d t R A J g.data pos ord cs
    ds g.rows pins real guard g.positive
  obtain ⟨mk,pick⟩ := choose_marker W k l N x f free B h T R near A J fn pos decoded g.enum ord
    g.early roles g.rows.key_eq g.live g.mode
  have pl := chosen_place W k l N x f free B h T y R near A J fn pos mk ord g.early pick
    sorted.dates ds.dates
  obtain ⟨deny,base⟩ := ordered_base W k l N x f B h T S v y s d t R A J fn g.data pos decoded
    I D ord pl sorted ds.dates classes_ok g.load_eq g.two g.size g.cut
  have loc := locate_slots W k l N f free B T t (Ledger.basis I W.layout D) R A J fn
    base.zero.install M cs g.own g.sink g.ok g.rows g.early (fun _ => rfl) real g.late hits
  have tab := ledger_table W k l N x f free B h T S v y s d t R near A J fn pos mk ord M cs I D
    g ds roles pins pick deny base
  have status := chosen_status W k l N x f free B h T R near A J fn pos mk ord g.early pick
  have age := chosen_age W k l N x f free B h T R near A J fn pos mk ord g.early pick
    I g.first_date g.triple
  exact chronology W k l N x f B h T S v y s d t R near A J fn g.data pos decoded mk
    I D ord deny base loc g.edge sorted.dates ds.dates status tab g.sink age g.wide g.width g.peak
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.ordered_chronology
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
