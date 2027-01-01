import HeavyRunDistance2752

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
variable (a : Trials (Fin q)) (i : Fin q) (date dst : ℕ)
variable (lo : ℕ) (cost : ℚ)

def fromSite (r : ℕ) : Leg :=
  ⟨r,date,((Event.path k ((unpack q a).1 i)).site r).val,dst⟩

def Immediate :=
  ¬ center k a i lo →
    adjacentRelease (Event.path k (unpack q a).2) (fromSite k a i date dst lo) ∧
    (fromSite k a i date dst lo).delta ≤ cost

theorem off_release (hl : lo ≤ 44) (im : Immediate k a i date dst lo cost)
    (paid : price k a i date dst ≤ cost) (no : ¬ center k a i (endAt (center k a i) lo)) :
    adjacentRelease (Event.path k (unpack q a).2)
      (fromSite k a i date dst (endAt (center k a i) lo)) ∧
    (fromSite k a i date dst (endAt (center k a i) lo)).delta ≤ cost := by
  generalize eq : endAt (center k a i) lo = r at no ⊢
  have sp := spec (center k a i) lo hl
  rw [eq] at sp
  rcases sp.1.eq_or_lt with e|e
  · rw [← e] at no ⊢
    exact im no
  cases r with
  | zero => omega
  | succ r =>
    have c := inside (center k a i) lo r (by omega) (by omega) hl
    exact ⟨NearArc.central_release (Event.path k (unpack q a).2) (Event.path k ((unpack q a).1 i)) r date dst c,
      (charge k a i date dst r ⟨by omega,c,no⟩).trans paid⟩

theorem truncation (h : receivesAt k a date dst) (hd : date ≤ 45)
    (c : center k a i 44) : (fromSite k a i date dst 44).delta = 0 := by
  have adj : adjacentRelease (Event.path k (unpack q a).2) (fromSite k a i date dst 44) := by
    refine ⟨1,by decide,?_⟩
    unfold center at c
    simp only [fromSite,c]
  by_contra nz
  obtain ⟨z,hz⟩ := h
  have lag := release_low _ (fromSite k a i date dst 44) adj z hz nz
  change (if z then 9 else 10) ≤ date-44 at lag
  split at lag <;> omega
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.off_release
#print axioms MarkerTerms.Menus.Book.Run.truncation
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
