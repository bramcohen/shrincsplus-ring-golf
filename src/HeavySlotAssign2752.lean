import HeavySlotRest2752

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
variable (ord : Fin m ≃ ↥(A ∪ R))
open Sequence
variable (cs : List (Code X))
variable (ds : Design W l N f y R A pos ord)
  (rows : Passing W k l N f B T t A J (xs:=xs) (ys:=ys) cs)
  (pin : ∀ p ∈ J, Pins W k l N f B T t R A pos ord p)
  (real : ∀ p ∈ J, ∀ w, Ledger.Physical (Event.path k (unpack q (t p)).2) W.layout.first
    (W.layout.atSite (ord w).val))
  (guard : ∀ p ∈ J, ∀ i, (W.layout.atSite (ord (pos.guard i)).val).point =
    (Event.path k (unpack q (t p)).2).site 44 + (d i).val)
include data ds rows pin real guard

theorem assign_row (p : ↥T) (hp : p ∈ J) :
    ∃ g : Fin m → Fin q, (∀ w, Hits W k l N f B T t R A ord p w (g w)) ∧
      encodes xs ys (g ∘ pos.marker) p.val.1.val.2.2 ∧
      (∀ i, p.val.1.val.2.1 (.inr i) = g (pos.guard i)) ∧
      ∀ z i, ordinaryName k W.layout.first.val l N f B h p.val z i = g (pos.entry z i) := by
  obtain ⟨e,he⟩ := key_embedding _ xs ys (rows.key_eq p hp)
  have forced : ∀ a, Hits W k l N f B T t R A ord p (designated l N f pos a)
      (label W k l N f B h T p e a) := by
    rintro (i|i|⟨z,i⟩)
    · exact pin_hit W k l N x f B h T S v y s d t R A data pos ord p (pin p hp) e he i
    · exact guard_hit W k l N x f B h T S v y s d t R A data pos ord p i
        (by rw [ds.guard,BandSites.Role.date]) (guard p hp i)
    exact arrival_hit W k l N x f B h T S v y s d t R A data pos ord p z i ds.dates
      (real p hp _) (ds.role z i)
  obtain ⟨g,hg,hit⟩ := assign _ ds.inject _ _ forced
    (outside W k l N f B T y t R A J pos ord cs ds rows p hp)
  exact ⟨g,hit,⟨e,he,fun i => (hg (.inl i)).symm⟩,
    fun i => (hg (.inr (.inl i))).symm,fun z i => (hg (.inr (.inr ⟨z,i⟩))).symm⟩

theorem names_exist (positive : 0 < q) :
    ∃ g : ↥T → Fin m → Fin q, Decodes k W.layout.first.val l N f B h T J g pos ∧
      ∀ p ∈ J, ∀ w, Hits W k l N f B T t R A ord p w (g p w) := by
  letI : Nonempty (Fin q) := ⟨⟨0,positive⟩⟩
  choose! g hg using assign_row W k l N x f B h T S v y s d t R A J data pos ord cs ds rows pin real guard
  exact ⟨g,⟨fun p hp => (hg p hp).2.1,fun p hp => (hg p hp).2.2.1,
    fun p hp => (hg p hp).2.2.2⟩,fun p hp => (hg p hp).1⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.assign_row
#print axioms MarkerTerms.Menus.Book.Run.names_exist
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
