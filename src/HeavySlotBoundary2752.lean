import HeavySlotBounds2752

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

def Boundary :=
  nearTag xs = 0 ∨
  (∃ i : Fin xs.length, Contacts.Sieve.Large.Direct.near (xs.get i) ∧
    Marked W k l N x f B h T J names pos (.inl i) (xs.get i).1 u.date) ∨
  ∃ (hj : W.layout.first.val < 36) (z : Fin 11) (c : Fin 4) (g : FreeKey)
    (mask : Fin 11 → Words.Mask), nearTag xs = g.1.val+1 ∧
    (∀ p ∈ J, freeCase k W.layout.first.val l N x hj p.val.1.val z c g) ∧
    ∀ r j, (W.layout.atSite (u.p r).val).role.root = some j →
      j = W.layout.first ∨ j.val ∈ Paid.dates W.layout.first.val (atOne z (some c)) mask

include data e in
theorem at_boundary (group : Boundary W k l N x f B h T t b R A J names u pos)
    (p : ↥T) (hp : p ∈ J) (a : Fin xs.length)
    (na : Contacts.Sieve.Large.Direct.near (xs.get a)) (i : Fin 9)
    (hi : i.val = (xs.get a).1.val) :
    EndCase W k l N f B h T t b R A J names u p (pos.marker (.inl a)) i := by
  have tag := near_age e (List.get_mem xs a) na
  rcases group with empty|⟨r,nr,marked⟩|⟨hj,z,c,g,mask,hg,free,roots⟩
  · omega
  · have eq := right_unique e a r na nr
    subst r
    exact marked_end W k l N x f B h T S v y s d t b R A J names u data pos (.inl a) (xs.get a).1 marked p hp i hi
  exact waived_end W k l N x f B h T S v y s d t b R A J names u data hj p z c g (free p hp) mask roots _ i (by omega)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.at_boundary
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
