import HeavySlotModes2752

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

theorem marker_clock (roles : FirstRoles W l N f R A pos ord) (i : Fin xs.length) :
    (W.layout.atSite (ord (pos.marker (.inl i))).val).role.date =
      W.layout.first.val+1+(xs.get i).1.val := by
  obtain ⟨a,ha,age⟩ := roles (.inl i)
  rw [ha,Role.date,age]
  rfl

include e read in
theorem choose_marker (roles : FirstRoles W l N f R A pos ord)
    (keys : ∀ p ∈ J, key p.val.1.val.2.2 = (xs,ys)) (live : J.Nonempty)
    (mode : Modes W k l N x f free B h T near J hj) :
    ∃ mark, Chosen W k l N x f free B h T R near A J names pos mark ord hj := by
  obtain ⟨p,hp⟩ := live
  have same : nearTag xs = nearTag p.val.1.val.2.2.1 :=
    (congrArg (fun pair : PairKey => nearTag pair.1) (keys p hp)).symm
  have active : J.Nonempty := ⟨p,hp⟩
  let day := fun w => (W.layout.atSite (ord w).val).role.date
  rcases mode with ⟨hn,empty,no⟩|⟨hn,empty,z,c,g,hf,waive⟩|⟨hn,empty,j,yes⟩|⟨hn,z,c,j,hf,force,comp⟩
  · exact ⟨none,.inl ⟨rfl,hn,empty,.inl (same.trans (no p hp))⟩⟩
  · exact ⟨none,.inl ⟨rfl,hn,empty,.inr ⟨z,c,g,hf,same.trans (waive p hp).1,waive⟩⟩⟩
  · have tag := same.trans (yes p hp).1
    obtain ⟨i,na,rfl⟩ := index_at e j tag
    exact ⟨_,.inr ⟨i,rfl,hn,na,normal_slot W k l N x f B h T J names pos read
      (xs.get i).1 day i e tag na hj (marker_clock W l N f R A pos ord roles i) active empty yes⟩⟩
  have tag := same.trans (force p hp).1
  obtain ⟨i,na,rfl⟩ := index_at e j tag
  exact ⟨_,.inr ⟨i,rfl,hn,na,forced_slot W k l N x f B h T J names pos read
    (xs.get i).1 day i e tag na hj (marker_clock W l N f R A pos ord roles i) active z c hf force comp⟩⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.marker_clock
#print axioms MarkerTerms.Menus.Book.Run.choose_marker
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
