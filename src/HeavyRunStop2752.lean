import HeavyLogInstall2752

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
variable (C : ℕ → Prop)
def ends (a : ℕ) := insert 44 ((range 44).filter fun s => a ≤ s ∧ ¬ C s)
def endAt (a : ℕ) := (ends C a).min' ⟨44,mem_insert_self ..⟩

theorem spec (a : ℕ) (ha : a ≤ 44) :
    a ≤ endAt C a ∧ endAt C a ≤ 44 ∧ (endAt C a < 44 → ¬ C (endAt C a)) := by
  have mem : endAt C a ∈ ends C a := min'_mem _ _
  rcases mem_insert.mp mem with e|e
  · rw [e]
    exact ⟨ha,le_rfl,by omega⟩
  obtain ⟨h,l,n⟩ := mem_filter.mp e
  exact ⟨l,(mem_range.mp h).le,fun _ => n⟩

theorem inside (a r : ℕ) (lo : a ≤ r) (hi : r < endAt C a) (ha : a ≤ 44) : C r := by
  by_contra e
  have hr := (spec C a ha).2.1
  exact hi.not_ge (min'_le (ends C a) r (mem_insert_of_mem
    (mem_filter.mpr ⟨mem_range.mpr (by omega),lo,e⟩)))

theorem extend (a r : ℕ) (lo : a ≤ r) (hi : r < 44) (h : C r)
    (old : r ≤ endAt C a) : r < endAt C a := by
  rcases old.eq_or_lt with e|e
  · subst r
    exact False.elim ((spec C a (by omega)).2.2 hi h)
  exact e
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.spec
#print axioms MarkerTerms.Menus.Book.Run.inside
#print axioms MarkerTerms.Menus.Book.Run.extend
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
