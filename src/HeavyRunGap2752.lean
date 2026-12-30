import HeavyRunDeparture2752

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

theorem separated (hl : lo ≤ 44) (le : lo ≤ date) (hd : date ≤ 45)
    (h : receivesAt k a date dst)
    (hit : ((Event.path k ((unpack q a).1 i)).site date).val = dst)
    (im : Immediate k a i date dst lo cost) (paid : price k a i date dst ≤ cost) :
    endAt (center k a i) lo < date ∧
    (fromSite k a i date dst (endAt (center k a i) lo)).delta ≤ cost := by
  have faraway := far k a date dst h
  have miss : ¬ center k a i date := by
    intro same
    exact centered _ _ _ faraway (hit.symm.trans (congrArg Fin.val same))
  have before : endAt (center k a i) lo ≤ date :=
    le_of_not_gt fun lt => miss (inside _ _ _ le lt hl)
  have strict : endAt (center k a i) lo < date := by
    rcases before.eq_or_lt with e|e
    · have off := off_release k a i date dst lo cost hl im paid (by rw [e]; exact miss)
      have adj := off.1
      rw [e] at adj
      obtain ⟨j,hj,eq⟩ := adj
      simp only [fromSite,hit] at eq
      exact False.elim (apart _ _ _ faraway ⟨j,hj,eq⟩)
    exact e
  refine ⟨strict,?_⟩
  by_cases c : center k a i (endAt (center k a i) lo)
  · have sp := spec (center k a i) lo hl
    have e := le_antisymm sp.2.1 (le_of_not_gt fun lt => sp.2.2 lt c)
    rw [e] at c ⊢
    rw [truncation _ _ _ _ _ h hd c]
    exact (nonneg _ _ _ _ _).trans paid
  exact (off_release k a i date dst lo cost hl im paid c).2
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.separated
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
