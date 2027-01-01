import HeavySlotUnion2752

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

def turn (z : Fin 11) (i : Paid.Recovery.Rank l f z) :=
  time z (prior ((y z).2 (.inr (.inl i))).1)

structure SinkSites : Prop where
  guard : ∀ i, (W.layout.atSite (sink (.inl i)).val).role = .guard
  arrival : ∀ z i, ∃ a, (W.layout.atSite (sink (.inr ⟨z,i⟩)).val).role = .arrival a ∧
    a.val = turn l f y z i

theorem design (dis : Disjoint A R) (sites : SinkSites W l N f y R sink) :
    Design W l N f y R A (positions W l N f R A ord first sub sink) ord := by
  refine ⟨inj W l N f R A ord first sub sink dis,?_,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨i,hi⟩ := sink.surjective ⟨(ord w).val,hw⟩
    refine ⟨.inr i,ord.injective (Subtype.ext ?_)⟩
    rw [design_eq,right_at,hi]
  · intro w hw
    obtain ⟨i,hi⟩ := first.surjective ⟨(ord w).val,hw⟩
    refine ⟨i,ord.injective (Subtype.ext ?_)⟩
    simp only [positions,left_at,hi]
  · intro z i
    obtain ⟨a,role,dt⟩ := sites.arrival z i
    simp only [Register.site,positions,right_at,role,BandSites.Role.date]
    exact dt
  · intro z i
    obtain ⟨a,role,_⟩ := sites.arrival z i
    exact ⟨a,by simp only [positions,right_at,role]⟩
  intro i
  simp only [positions,right_at,sites.guard]
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.design
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
