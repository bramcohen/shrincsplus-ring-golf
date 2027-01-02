import HeavyRunStop2752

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

theorem lead (r : ℕ) (hi : r < 44) (h : C r) :
    (C 0 ∧ r < endAt C 0) ∨
    ∃ d < r, ¬ C d ∧ C (d+1) ∧ r < endAt C (d+1) := by
  induction r with
  | zero => exact .inl ⟨h,extend C 0 0 le_rfl hi h (Nat.zero_le _)⟩
  | succ r ih =>
    by_cases prev : C r
    · rcases ih (by omega) prev with ⟨h0,old⟩|⟨d,hd,n,c,old⟩
      · exact .inl ⟨h0,extend C 0 _ (Nat.zero_le _) hi h old⟩
      exact .inr ⟨d,by omega,n,c,extend C (d+1) _ (by omega) hi h old⟩
    exact .inr ⟨r,by omega,prev,h,extend C (r+1) _ le_rfl hi h
      (spec C (r+1) hi.le).1⟩

theorem cover (p : ↥T) (i : Fin q)
    (zero : C 0 → i ∈ S)
    (arrive : ∀ d, d < 44 → ¬ C d → C (d+1) →
      ∃ w, names p w = i ∧ u.date w = d ∧ endAt C (d+1) ≤ release p w)
    (r : ℕ) (hi : r < 44) (h : C r) :
    InRange u (names p) i (release p) S (endAt C 0) r := by
  rcases lead C r hi h with ⟨h0,hr⟩|⟨d,hd,n,c,hr⟩
  · exact .inl ⟨zero h0,hr⟩
  obtain ⟨w,e,g,bound⟩ := arrive d (by omega) n c
  exact .inr ⟨w,e,by omega,hr.trans_le bound⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.lead
#print axioms MarkerTerms.Menus.Book.Run.cover
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
