import HeavySlotModeAge2752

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
variable (hj : W.layout.first.val < 36)

theorem chosen_boundary
    (pick : Chosen W k l N x f free B h T R near A J names pos mark u.p hj)
    (dates : ∀ w, u.date w = (W.layout.atSite (u.p w).val).role.date)
    (own : W.Owned) (choice : (xs,ys) ∈ W.choices)
    (sink : ∀ g ∈ R, (W.layout.atSite g).role.root = none)
    (supp : Support W free A M (xs,ys)) : Boundary W k l N x f B h T t b R A J names u pos := by
  rcases pick with ⟨_,_,_,zero|⟨z,c,g,hf,tag,waive⟩⟩|⟨i,_,_,na,group⟩
  · exact .inl zero
  · refine .inr (.inr ⟨hj,z,c,g,M,tag,waive,?_⟩)
    rw [← hf]
    exact root_date W free R A u.p M supp own choice sink
  refine .inr (.inl ⟨i,na,?_⟩)
  have eq : u.date = fun w => (W.layout.atSite (u.p w).val).role.date := funext dates
  rw [eq]
  exact group
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.chosen_boundary
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
