import HeavyLogDates2752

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
structure VisitProof : Prop where
  width : u.width = Event.width k
  label : ∀ p ∈ J, ∀ i,
    LocalVisits k u (names p) i (tested (names p) i)
      (imageAt k l N f B T J names (names p) i)
      (tapes k l N f B T p i) (release p) S (start p i)
  reads : ∀ p ∈ J, ∀ z a, ∀ i ∈ localBits z (l z) (f z) (Reference.word k x z) (y z) a,
    let g := (h p.val.1).listing.names p.val.2 z a
    time z i ∈ allDates u (names p) g (release p) S (start p g)
  bonus : ∀ p ∈ J, near = true → ∃ i s,
    s ∈ allDates u (names p) i (release p) S (start p i) ∧
    Near k (unpack q (t p)).1 (unpack q (t p)).2 l f
      ((h p.val.1).listing.names p.val.2) i s

theorem covered_at
    (ok : W.VisitProof k l N x f B h T S y t b R near A J names u tested release start)
    (p : ↥T) (hp : p ∈ J) :
    Nonempty (Covered k W.layout.first.val l N x f B h T S y t u.process J names near tested
      (names p)) := by
  have each (i : Fin q) := Visits.covers k u (names p) i (tested (names p) i)
    (imageAt k l N f B T J names (names p) i)
    (tapes k l N f B T p i) (release p) S ok.width
    (Paid.Carry.hit k l N f B T J names p hp i) (mem_image_of_mem _ hp) (start p i)
    (ok.label p hp i)
  choose step eq using each
  refine ⟨⟨step,p,hp,rfl,?_,?_⟩⟩
  · intro z a i hi
    rw [eq]
    exact ok.reads p hp z a i hi
  intro hn
  obtain ⟨i,s,mem,ne⟩ := ok.bonus p hp hn
  exact ⟨i,s,by rw [eq]; exact mem,ne⟩
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.covered_at
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
