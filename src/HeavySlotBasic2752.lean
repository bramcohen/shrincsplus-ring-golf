import HeavySlotProvider2752
import HeavyNearCost2752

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
variable (L : Finset (Index k l N q)) (D : Finset (List Arc)) (n : List Arc → ℕ)
variable (provider : Provider k l N x S v s d j hj c G L)
  (gate : ∀ a r, s.gate j a r → Event.regular k a r ∧ Paid.prior k j a r)
  (blocked : ∀ a r, s.gate j a r → Meeting.blocked k a r j) (nn : 0 ≤ G)
  (live : L ⊆ liveSet s k j l D n c N d x S)
include provider gate blocked nn live

theorem basic_columns (m : Option (Fin 6)) :
    NearArc.Regular k j s l c N d x S v L empty (basic k j l N x hj m)
      (baseRate v (take j hj x.2) m * (G/2048)^N.val) := by
  intro active H refs
  cases m with
  | none =>
    have group : Cohort k l N x empty empty (L.filter (basic k j l N x hj none)) false j hj H 0 :=
      .inl ⟨rfl,rfl,rfl,rfl,fun i => ⟨(mem_filter.mp i.property).2,(refs i).2⟩⟩
    have col := from_provider k l N x empty empty _ S v s d false j hj H 0 c G L D n
      provider gate blocked nn (filter_subset _ _) live (fun i => (refs i).1) group
    simpa only [frontUnit,Bool.toNat_false,pow_zero,one_mul,baseRate] using col
  | some m =>
    have group : Cohort k l N x empty empty (L.filter (basic k j l N x hj (some m))) true j hj H m.succ :=
      .inr (.inr (.inl ⟨rfl,rfl,rfl,m,rfl,fun i =>
        ⟨(mem_filter.mp i.property).2,(refs i).2⟩⟩))
    obtain ⟨u,hu⟩ := active
    have row : normalCase k j l N x hj u (some m) := (mem_filter.mp hu).2
    have price : baseRate v (take j hj x.2) (some m) = frontUnit v true m.succ := by
      rw [baseRate,if_pos row.2.1]
      simp only [frontUnit,Bool.toNat_true,pow_one]
      ring
    rw [price]
    exact from_provider k l N x empty empty _ S v s d true j hj H m.succ c G L D n
      provider gate blocked nn (filter_subset _ _) live (fun i => (refs i).1) group
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.basic_columns
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
