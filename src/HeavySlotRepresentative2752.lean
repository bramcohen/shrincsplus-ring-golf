import HeavySlotAccount2752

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
open Target
variable (rep p : ↥T)
open _root_.Uniform2752.Heavy.Middle.Contact (Sinks)
variable (D : X → ℕ) (first : Pick xs ys ≃ ↥(W.footprint (xs,ys)))
  (sinks : Sinks (plan v k l f) N.val ≃ ↥R)

structure Representative : Prop where
  frontRank : Nonempty (FirstRank W first D)
  other : ∀ i ∈ A, i ∉ W.footprint (xs,ys) → D i = 0
  zero : ∀ i, D (sinks (.inl i)).val = 0
  ded : ∀ z i, D (sinks (.inr ⟨z,i⟩)).val = (l z).fromState.1.val + i.val
  guards : ∀ i, (W.layout.atSite (sinks (.inl i)).val).role = .guard
  arrivals : ∀ z i, ∃ a, (W.layout.atSite (sinks (.inr ⟨z,i⟩)).val).role = .arrival a ∧
    a.val = turn l f y z ((numbering k l f v y z).symm i)
  align : ∀ i, (W.layout.atSite (sinks (.inl i)).val).point =
    (Event.path k (unpack q (t rep)).2).site 44 + (d i).val
  roles : ∀ a, ∃ i, (W.layout.atSite (first a).val).role = .first W.layout.first i ∧
    i.val = pickAge xs ys a
  frames : ∀ a, (firstFrame k (unpack q (t rep)).2 W.layout.first.val).atSite (pickAge xs ys a)
    (W.layout.atSite (first a).val).point (1024+coordX xs ys a)

include data in
theorem all_ranked
    (r : Representative W k l N f B T v y d t R A rep D first sinks) :
    Ranked W k l N f B T v y d t R A J D first sinks := by
  refine ⟨r.frontRank,r.other,r.zero,r.ded,r.guards,r.arrivals,?_,r.roles,?_⟩
  · intro p _ i
    rw [r.align,(common_path W k l N x f B h T S v y s d t data rep p).site 44 le_rfl]
  intro p _ a
  rw [← common_frame W k l N x f B h T S v y s d t data rep p]
  exact r.frames a
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.all_ranked
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
