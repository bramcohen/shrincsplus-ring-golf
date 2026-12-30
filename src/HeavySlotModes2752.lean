import HeavySlotLocated2752
import Uniform2752InteriorBandTriples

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

def Modes :=
  (near = false ∧ NoForced W k l N f B h T J ∧
    (∀ p ∈ J, normalCase k W.layout.first.val l N x hj p.val.1.val none)) ∨
  (near = false ∧ NoForced W k l N f B h T J ∧
    ∃ z c (g : FreeKey), free = atOne z (some c) ∧
      ∀ p ∈ J, freeCase k W.layout.first.val l N x hj p.val.1.val z c g) ∨
  (near = true ∧ NoForced W k l N f B h T J ∧
    ∃ j, ∀ p ∈ J, normalCase k W.layout.first.val l N x hj p.val.1.val (some j)) ∨
  (near = true ∧ ∃ z c (j : Fin 6), f = atOne z (some c) ∧
    (∀ p ∈ J, forceCase k W.layout.first.val l N x hj p.val.1.val z c j) ∧
    ∀ p ∈ J, ∃ i, Named p.val.1.val.2.2 j.val i ∧ (h p.val.1).forced = singletonAt i z)

def Chosen :=
  (mark = none ∧ near = false ∧ NoForced W k l N f B h T J ∧
    (nearTag xs = 0 ∨ ∃ z c (g : FreeKey), free = atOne z (some c) ∧ nearTag xs = g.1.val+1 ∧
      ∀ p ∈ J, freeCase k W.layout.first.val l N x hj p.val.1.val z c g)) ∨
  (∃ i : Fin xs.length, mark = some (pos.marker (.inl i)) ∧ near = true ∧
    Contacts.Sieve.Large.Direct.near (xs.get i) ∧
    Marked W k l N x f B h T J names pos (.inl i) (xs.get i).1
      (fun w => (W.layout.atSite (ord w).val).role.date))

include e in
theorem index_at (j : Fin 6) (tag : nearTag xs = j.val+1) :
    ∃ i : Fin xs.length, Contacts.Sieve.Large.Direct.near (xs.get i) ∧ (xs.get i).1 = j := by
  have ex : ∃ a ∈ xs.toFinset, Contacts.Sieve.Large.Direct.near a := by
    by_contra no
    have hz : nearTag xs = 0 := (Contacts.Sieve.Large.Profile.zero _ _).mpr no
    omega
  obtain ⟨a,ha,na⟩ := ex
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp ha)
  have ht := near_age e (List.get_mem xs i) na
  exact ⟨i,na,Fin.ext (by omega)⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.index_at
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
