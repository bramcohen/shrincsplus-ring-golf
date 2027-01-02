import HeavySlotSort2752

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
variable (sink : Raw l N f ≃ ↥R)
variable (D : X → ℕ)

structure FirstRank where
  rank : Pick xs ys ≃ Fin (Fintype.card (Pick xs ys))
  value : ∀ i, D (first i).val = (rank i).val
  sorted : ∀ i j, rank i < rank j →
    (W.layout.atSite (first i).val).role.date ≤ (W.layout.atSite (first j).val).role.date

theorem first_order (rank : FirstRank W first D) :
    Nonempty (ClassOrder W D (A ∪ R) ord (positions W l N f R A ord first sub sink).marker 0) := by
  refine ⟨⟨rank.rank,?_,?_⟩⟩
  · intro i
    simpa only [positions,left_at,Nat.zero_add] using rank.value i
  intro i j lt
  simpa only [positions,left_at] using rank.sorted i j lt

theorem nonzero
    (other : ∀ x ∈ A, x ∉ W.footprint (xs,ys) → D x = 0)
    (zero : ∀ i, D (sink (.inl i)).val = 0)
    (w : Fin m) :
    D (ord w).val = 0 ∨ (∃ i, w = (positions W l N f R A ord first sub sink).marker i) ∨
      (∃ z i, w = (positions W l N f R A ord first sub sink).entry z i) := by
  rcases mem_union.mp (ord w).property with ha|hr
  · by_cases mem : (ord w).val ∈ W.footprint (xs,ys)
    · obtain ⟨i,hi⟩ := first.surjective ⟨(ord w).val,mem⟩
      exact .inr (.inl ⟨i,ord.injective (Subtype.ext (by simp only [positions,left_at,hi]))⟩)
    exact .inl (other _ ha mem)
  obtain ⟨j,hj⟩ := sink.surjective ⟨(ord w).val,hr⟩
  rcases j with i|⟨z,i⟩
  · exact .inl (by simpa only [hj] using zero i)
  exact .inr (.inr ⟨z,i,ord.injective (Subtype.ext (by simp only [positions,right_at,hj]))⟩)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.first_order
#print axioms MarkerTerms.Menus.Book.Run.nonzero
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
