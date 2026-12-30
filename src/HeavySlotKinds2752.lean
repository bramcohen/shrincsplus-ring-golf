import HeavySlotFront2752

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

def Ordinary (g : BandSites.Site) :=
  Regular g W.layout.first ∧ g.role.root ≠ none

def RootSites (pair : PairKey) :=
  ∀ w, (ord w).val ∈ A → (ord w).val ∈ W.footprint pair ∨
    Ordinary W (W.layout.atSite (ord w).val)

def Kind (w : Fin m) :=
  (∃ a, pos.marker a = w ∧ ∃ i,
    (W.layout.atSite (ord w).val).role = .first W.layout.first i) ∨
  (∃ i, pos.guard i = w ∧ (W.layout.atSite (ord w).val).role = .guard) ∨
  (∃ z i, pos.entry z i = w ∧ ∃ a, (W.layout.atSite (ord w).val).role = .arrival a) ∨
  Ordinary W (W.layout.atSite (ord w).val)

theorem kind_of_design (ds : Design W l N f y R A pos ord)
    (roles : FirstRoles W l N f R A pos ord) (roots : RootSites W R A ord (xs,ys))
    (w : Fin m) : Kind W l N f R A pos ord w := by
  have first (a : Pick xs ys) (eq : pos.marker a = w) : Kind W l N f R A pos ord w := by
    obtain ⟨i,role,_⟩ := roles a
    exact .inl ⟨a,eq,i,eq ▸ role⟩
  rcases mem_union.mp (ord w).property with ha|hr
  · rcases roots w ha with hf|hg
    · obtain ⟨a,eq⟩ := ds.first w hf
      exact first a eq
    exact .inr (.inr (.inr hg))
  obtain ⟨a,eq⟩ := ds.sink w hr
  rcases a with a|i|⟨z,i⟩
  · exact first a eq
  · change pos.guard i = w at eq
    exact .inr (.inl ⟨i,eq,eq ▸ ds.guard i⟩)
  change pos.entry z i = w at eq
  exact .inr (.inr (.inl ⟨z,i,eq,eq ▸ ds.role z i⟩))
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.kind_of_design
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
