import HeavySlotOffsets2752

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
open _root_.Uniform2752.Heavy.Middle.Contact (Sinks)
variable (sinks : Sinks (plan v k l f) N.val ≃ ↥R) (D : X → ℕ)

theorem classes (sites : SinkSites W l N f y R (sortedSinks k l N f v y R sinks))
    (frontRank : FirstRank W first D)
    (other : ∀ x ∈ A, x ∉ W.footprint (xs,ys) → D x = 0)
    (zero : ∀ i, D (sinks (.inl i)).val = 0)
    (ded : ∀ z i, D (sinks (.inr ⟨z,i⟩)).val = (l z).fromState.1.val + i.val) :
    Classes W l N f R A (positions W l N f R A ord first sub (sortedSinks k l N f v y R sinks)) D ord := by
  let g := (sortedSinks k l N f v y R sinks)
  refine ⟨nonzero W l N f R A ord first sub g D other zero,
    first_order W l N f R A ord first sub g D frontRank,?_⟩
  intro z
  have sz : (plan v k l f z).extra = Fintype.card (Paid.Recovery.Rank l f z) := by
    rw [Paid.Recovery.Rank,Fintype.card_fin]
    change (l z).count.val - (f z).isSome.toNat = _
    cases f z <;> rfl
  refine ⟨⟨(numbering k l f v y z).trans (finCongr sz),?_,?_⟩⟩
  · intro i
    simp only [positions,right_at]
    exact ded z (numbering k l f v y z i)
  intro i j lt
  have day (a : Paid.Recovery.Rank l f z) :
      (W.layout.atSite (g (.inr ⟨z,a⟩)).val).role.date = turn l f y z a := by
    obtain ⟨t,h,e⟩ := sites.arrival z a
    unfold g
    rw [h,BandSites.Role.date]
    exact e
  simp only [positions,right_at]
  exact (day i).trans_le ((turn_le k l f v y z i j lt).trans (day j).ge)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.classes
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
