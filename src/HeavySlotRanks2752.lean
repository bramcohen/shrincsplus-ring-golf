import HeavySlotOrdered2752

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
variable (I : Uniform2752InteriorBandRates.Inputs) (D : X → ℕ)
open Sequence
variable (g : Ground W k l N x f free B h T S v y s d t R near A J (xs:=xs) (ys:=ys) M cs I D)
open _root_.Uniform2752.Heavy.Middle.Contact (Sinks)
variable (first : Pick xs ys ≃ ↥(W.footprint (xs,ys)))
  (sinks : Sinks (plan v k l f) N.val ≃ ↥R)

structure Ranked : Prop where
  frontRank : Nonempty (FirstRank W first D)
  other : ∀ i ∈ A, i ∉ W.footprint (xs,ys) → D i = 0
  zero : ∀ i, D (sinks (.inl i)).val = 0
  ded : ∀ z i, D (sinks (.inr ⟨z,i⟩)).val = (l z).fromState.1.val + i.val
  guards : ∀ i, (W.layout.atSite (sinks (.inl i)).val).role = .guard
  arrivals : ∀ z i, ∃ a, (W.layout.atSite (sinks (.inr ⟨z,i⟩)).val).role = .arrival a ∧
    a.val = turn l f y z ((numbering k l f v y z).symm i)
  align : ∀ p ∈ J, ∀ i, (W.layout.atSite (sinks (.inl i)).val).point =
    (Event.path k (unpack q (t p)).2).site 44 + (d i).val
  roles : ∀ a, ∃ i, (W.layout.atSite (first a).val).role = .first W.layout.first i ∧
    i.val = pickAge xs ys a
  frames : ∀ p ∈ J, ∀ a,
    (firstFrame k (unpack q (t p)).2 W.layout.first.val).atSite (pickAge xs ys a)
      (W.layout.atSite (first a).val).point (1024+coordX xs ys a)

variable (ranked : Ranked W k l N f B T v y d t R A J D first sinks)
  (sub : W.footprint (xs,ys) ⊆ A)
  (sink : Raw l N f ≃ ↥R)
include ranked

theorem ranked_roles : FirstRoles W l N f R A (positions W l N f R A ord first sub sink) ord := by
  intro a
  simpa only [positions,left_at] using ranked.roles a

theorem ranked_pins (p : ↥T) (hp : p ∈ J) :
    Pins W k l N f B T t R A (positions W l N f R A ord first sub sink) ord p := by
  intro a
  obtain ⟨i,role,age⟩ := ranked.roles a
  constructor
  · simp only [positions,left_at,role,Role.date,age]
  simpa only [positions,left_at] using ranked.frames p hp a
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.ranked_roles
#print axioms MarkerTerms.Menus.Book.Run.ranked_pins
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
