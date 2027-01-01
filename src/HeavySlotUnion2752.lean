import HeavySlotAssign2752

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
open Sequence
variable {xs : List Arc} {ys : List Marker}
  (ord : Fin m ≃ ↥(A ∪ R))
  (first : Pick xs ys ≃ ↥(W.footprint (xs,ys)))
  (sub : W.footprint (xs,ys) ⊆ A)

abbrev Raw (l : Timeline) (N : Fin 5) (f : Setting) :=
  Fin N.val ⊕ (Σ z : Fin 11, Paid.Recovery.Rank l f z)

variable (sink : Raw l N f ≃ ↥R)

def place : TicketSlot l N f xs ys → Fin m
  | .inl i => ord.symm ⟨(first i).val,mem_union_left _ (sub (first i).property)⟩
  | .inr i => ord.symm ⟨(sink i).val,mem_union_right _ (sink i).property⟩

def positions : Positions l N f xs ys m where
  marker i := place W l N f R A ord first sub sink (.inl i)
  guard i := place W l N f R A ord first sub sink (.inr (.inl i))
  entry z i := place W l N f R A ord first sub sink (.inr (.inr ⟨z,i⟩))

theorem left_at (i : Pick xs ys) :
    (ord (place W l N f R A ord first sub sink (.inl i))).val = (first i).val := by
  rw [place,Equiv.apply_symm_apply]

theorem right_at (i : Raw l N f) :
    (ord (place W l N f R A ord first sub sink (.inr i))).val = (sink i).val := by
  rw [place,Equiv.apply_symm_apply]

theorem design_eq (i : TicketSlot l N f xs ys) :
    designated l N f (positions W l N f R A ord first sub sink) i =
      place W l N f R A ord first sub sink i := by
  rcases i with i|i|⟨z,i⟩ <;> rfl

theorem inj (dis : Disjoint A R) :
    Function.Injective (designated l N f (positions W l N f R A ord first sub sink)) := by
  intro i j eq
  rw [design_eq,design_eq] at eq
  have he := congrArg (fun w => (ord w).val) eq
  cases i <;> cases j <;> simp only [left_at,right_at] at he
  · exact congrArg Sum.inl (first.injective (Subtype.ext he))
  · rename_i a r
    exact False.elim (disjoint_left.mp dis (sub (first a).property) (by rw [he]; exact (sink r).property))
  · rename_i r a
    exact False.elim (disjoint_left.mp dis (sub (first a).property) (by rw [← he]; exact (sink r).property))
  exact congrArg Sum.inr (sink.injective (Subtype.ext he))
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.left_at
#print axioms MarkerTerms.Menus.Book.Run.right_at
#print axioms MarkerTerms.Menus.Book.Run.design_eq
#print axioms MarkerTerms.Menus.Book.Run.inj
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
