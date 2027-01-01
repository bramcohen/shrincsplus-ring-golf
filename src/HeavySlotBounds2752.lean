import HeavySlotClasses2752
import HeavyNearEnd2752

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

include e small in
theorem pick_coordinate (a : Pick xs ys) :
    0 ≤ coordX xs ys a ∧ coordX xs ys a ≤ size (pickAge xs ys a) ∧
    (pickAge xs ys a = 8 → 0 < coordX xs ys a) ∧
    (coordX xs ys a = size (pickAge xs ys a) →
      ∃ i : Fin xs.length, a = .inl i ∧ Contacts.Sieve.Large.Direct.near (xs.get i)) := by
  cases a with
  | inl i =>
    have hi : (xs.get i).2.val ≤ 2^(xs.get i).1.val :=
      (mem_filter.mp (e.valid _ (List.get_mem xs i))).2
    simp only [pickAge,coordX,size]
    refine ⟨by omega,by exact_mod_cast hi,by omega,fun eq => ⟨i,rfl,?_⟩⟩
    unfold Contacts.Sieve.Large.Direct.near
    exact_mod_cast eq
  | inr i =>
    obtain ⟨lo,hi⟩ := small _ (List.get_mem ys i)
    simp only [pickAge,coordX,size]
    have lt : ((ys.get i).2.val : ℤ) < 2^(6+(ys.get i).1.val) := by exact_mod_cast hi
    exact ⟨by omega,lt.le,fun _ => by omega,fun eq => (lt.ne eq).elim⟩

include e in
theorem right_unique (i j : Fin xs.length)
    (ni : Contacts.Sieve.Large.Direct.near (xs.get i))
    (nj : Contacts.Sieve.Large.Direct.near (xs.get j)) : i = j := by
  have nd : xs.Nodup := e.increasing.imp (by
    intro a b h eq
    subst b
    exact (lt_irrefl _) h.1)
  exact nd.get_inj_iff.mp (near_unique e (List.get_mem xs i) (List.get_mem xs j) ni nj)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.pick_coordinate
#print axioms MarkerTerms.Menus.Book.Run.right_unique
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
