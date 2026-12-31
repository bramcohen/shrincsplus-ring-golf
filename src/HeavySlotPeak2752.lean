import HeavySlotMenus2752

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
open Target
variable (rep p : ↥T)

theorem wide_iff (i : ℕ) (width : i = Event.width k) : i = 16 ↔ k = 0 := by
  rw [width]
  fin_cases k <;> decide

include data in
theorem row_peak (e : ℕ) (tests : ∀ z, MiddleBook.test k z (l z) ≤ e) :
    MiddleBand.peak k (unpack q (t p)).1 (unpack q (t p)).2
      (MiddleBand.survivors k (unpack q (t p)).1 (unpack q (t p)).2) ≤ e := by
  have good := (data.trial p).good
  have ref := physical_reflects k _ _ good.2.1 W.layout.first.val
  rw [good.2.2.1] at ref
  rw [MiddleBand.peak_le]
  intro b
  obtain ⟨h1,h2,h3⟩ := ref b
  have le := tests (earlyIndex b)
  rw [MiddleBook.test,if_pos (show (earlyIndex b).val < 9 from b.isLt),h1,h2,h3] at le
  exact le

theorem restrict_modes (hj : W.layout.first.val < 36)
    (mode : Modes W k l N x f free B h T near univ hj) :
    Modes W k l N x f free B h T near J hj := by
  have rest (empty : NoForced W k l N f B h T univ) : NoForced W k l N f B h T J :=
    fun p _ => empty p (mem_univ _)
  rcases mode with ⟨hn,empty,no⟩|⟨hn,empty,z,c,g,hf,waive⟩|⟨hn,empty,j,yes⟩|⟨hn,z,c,j,hf,force,comp⟩
  · exact .inl ⟨hn,rest empty,fun p _ => no p (mem_univ _)⟩
  · exact .inr (.inl ⟨hn,rest empty,z,c,g,hf,fun p _ => waive p (mem_univ _)⟩)
  · exact .inr (.inr (.inl ⟨hn,rest empty,j,fun p _ => yes p (mem_univ _)⟩))
  exact .inr (.inr (.inr ⟨hn,z,c,j,hf,fun p _ => force p (mem_univ _),
    fun p _ => comp p (mem_univ _)⟩))
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.wide_iff
#print axioms MarkerTerms.Menus.Book.Run.row_peak
#print axioms MarkerTerms.Menus.Book.Run.restrict_modes
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
