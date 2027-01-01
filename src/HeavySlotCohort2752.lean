import HeavySlotCharge2752
import HeavyRootColumn2752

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
open NearArc Target
variable (j : ℕ) (hj : j < 36) (H : ↥B → Reference q k j l f)
  (tag : Fin 7) (c : List Arc → ℕ) (G : ℚ)

def Cohort :=
  (near = false ∧ tag = 0 ∧ f = empty ∧ free = empty ∧
    ∀ i : ↥B, normalCase k j l N x hj i.val none ∧ (H i).forced = fun _ => ∅) ∨
  (near = false ∧ f = empty ∧ ∃ z b (w : FreeKey), tag = w.1.succ ∧ free = atOne z (some b) ∧
    ∀ i : ↥B, freeCase k j l N x hj i.val z b w ∧ (H i).forced = fun _ => ∅) ∨
  (near = true ∧ f = empty ∧ free = empty ∧ ∃ m : Fin 6, tag = m.succ ∧
    ∀ i : ↥B, normalCase k j l N x hj i.val (some m) ∧ (H i).forced = fun _ => ∅) ∨
  (near = true ∧ ∃ z b (m : Fin 6), tag = m.succ ∧ f = atOne z (some b) ∧ free = atOne z none ∧
    ∀ i : ↥B, forceCase k j l N x hj i.val z b m ∧
      ∃ a, Named i.val.2.2 m.val a ∧ (H i).forced = singletonAt a z)

theorem cohort_tag (group : Cohort k l N x f free B near j hj H tag) (i : ↥B) :
    nearTag i.val.2.2.1 = tag.val := by
  rcases group with ⟨_,rfl,_,_,g⟩|⟨_,_,_,_,_,rfl,_,g⟩|⟨_,_,_,_,rfl,g⟩|⟨_,_,_,_,rfl,_,_,g⟩
  · exact (g i).1
  · exact (g i).1.1
  · exact (g i).1.1
  exact (g i).1.1

theorem cohort_modes (early : W.layout.first.val < 36)
    (group : Cohort k l N x f free B near W.layout.first.val early h tag) :
    Modes W k l N x f free B h T near univ early := by
  rcases group with ⟨hn,_,_,_,g⟩|⟨hn,_,z,b,w,_,hf,g⟩|⟨hn,_,_,m,_,g⟩|⟨hn,z,b,m,_,hf,_,g⟩
  · exact .inl ⟨hn,fun p _ => (g p.val.1).2,fun p _ => (g p.val.1).1⟩
  · exact .inr (.inl ⟨hn,fun p _ => (g p.val.1).2,z,b,w,hf,fun p _ => (g p.val.1).1⟩)
  · exact .inr (.inr (.inl ⟨hn,fun p _ => (g p.val.1).2,m,fun p _ => (g p.val.1).1⟩))
  exact .inr (.inr (.inr ⟨hn,z,b,m,hf,fun p _ => (g p.val.1).1,fun p _ => (g p.val.1).2⟩))
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.cohort_tag
#print axioms MarkerTerms.Menus.Book.Run.cohort_modes
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
