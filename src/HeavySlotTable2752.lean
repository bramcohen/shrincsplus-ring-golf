import HeavySlotKinds2752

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

include data e small in
theorem table_of_design (ds : Design W l N f y R A pos u.p)
    (roles : FirstRoles W l N f R A pos u.p) (roots : RootSites W R A u.p (xs,ys))
    (group : Boundary W k l N x f B h T t b R A J names u pos)
    (pins : ∀ p ∈ J, Pins W k l N f B T t R A pos u.p p)
    (unique : ∀ r w, Ordinary W (W.layout.atSite (u.p r).val) →
      W.layout.atSite (u.p r).val = W.layout.atSite (u.p w).val → r = w)
    (safe : ∀ p ∈ J, ∀ w, Tips.Interior44 (Event.path k (unpack q (t p)).2)
      (W.layout.atSite (u.p w).val)) :
    Table W k l N f B h T t b R A J names u pos := by
  have kinds := kind_of_design W l N f y R A pos u.p ds roles roots
  refine ⟨?_,?_,?_,?_,fun r w reg rt => unique r w ⟨reg,rt⟩,safe⟩
  · intro p hp w
    rcases kinds w with ⟨a,rfl,_⟩|⟨_,_,hg⟩|⟨_,_,_,r,hr⟩|ho
    · exact .inr (.inl (at_front W k l N x f B h T S v y s d t b R A J names u data pos e small group roles p hp (pins p hp) a))
    · exact .inl hg
    · exact .inr (.inr ⟨⟨r,.inr (.inl hr)⟩,by simp [hr,Role.root]⟩)
    exact .inr (.inr ho.1)
  · intro w eq
    rcases kinds w with ⟨_,_,_,h1⟩|⟨i,hi,_⟩|⟨_,_,_,_,h1⟩|ho
    · simp [eq] at h1
    · exact ⟨i,hi⟩
    · simp [eq] at h1
    exact (ho.2 (by rw [eq]; rfl)).elim
  · intro w i eq
    rcases kinds w with ⟨a,ha,_⟩|⟨_,_,h1⟩|⟨_,_,_,_,h1⟩|ho
    · exact ⟨a,ha⟩
    · simp [eq] at h1
    · simp [eq] at h1
    exact (ho.1.2 (by rw [eq]; rfl)).elim
  intro w r eq
  rcases kinds w with ⟨_,_,_,h1⟩|⟨_,_,h1⟩|⟨z,i,hi,_⟩|ho
  · simp [eq] at h1
  · simp [eq] at h1
  · exact ⟨z,i,hi⟩
  exact (ho.2 (by rw [eq]; rfl)).elim
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.table_of_design
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
