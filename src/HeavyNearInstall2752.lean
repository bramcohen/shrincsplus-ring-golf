import HeavyNearBlock2752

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
variable (a : Pick xs ys) (j : Fin 6) (day : Fin m → ℕ)

def Status :=
  (mark = none ∧ near = false ∧ NoForced W k l N f B h T J) ∨
  ∃ a j, mark = some (pos.marker a) ∧ near = true ∧ Marked W k l N x f B h T J names pos a j day

include data in
theorem install_mark (limit : ∀ w, u.date w ≤ 45) (sorted : Monotone u.date)
    (entries : EntryClock l N f y pos u.date)
    (kind : Status W k l N x f B h T near J names pos mark u.date) :
    Placement k W.layout.first.val l N f B h T J names pos ∧
    Slots W k l N f B h T y t b R near A J names u pos mark := by
  rcases kind with ⟨rfl,rfl,empty⟩|⟨a,j,rfl,rfl,group⟩
  · refine ⟨.inl empty,limit,entries,?_,?_,?_,?_⟩
    · exact fun p hp z i => False.elim (empty_lanes W k l N f B h T J empty p hp z i)
    · simp
    · simp
    simp
  have place := placement W k l N x f B h T y J names pos a j u.date group sorted entries
  refine ⟨place,limit,entries,?_,?_,?_,?_⟩
  · exact fun p hp z i => ⟨pos.marker a,rfl,marked_lane W k l N x f B h T J names pos a j u.date group p hp z i⟩
  · intro w eq
    cases eq
    exact mark_early W k l N x f B h T J names pos a j u.date group
  · intro w eq p hp
    cases eq
    obtain ⟨bit,hbit⟩ := fixed_near W k l N x f B h T J names pos a j u.date group
    refine ⟨bit,?_⟩
    intro r hr same
    rw [← same]
    exact hbit r hr
  exact fun _ p hp => ⟨pos.marker a,rfl,marked_near W k l N x f B h T S v y s d t J names data pos a j u.date group p hp⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.install_mark
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
