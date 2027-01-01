import HeavySlotBasic2752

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

theorem waived_columns (z : Fin 11) (b : Fin 4) (w : FreeKey) :
    NearArc.Regular k j s l c N d x S v L (atOne z (some b)) (waived k j l N x hj z b w)
      (freeRate j v (take j hj x.2) (time z b) w * (G/2048)^N.val) := by
  intro active H refs
  have group : Cohort k l N x empty (atOne z (some b)) (L.filter (waived k j l N x hj z b w))
      false j hj H w.1.succ :=
    .inr (.inl ⟨rfl,rfl,z,b,w,rfl,rfl,fun i => ⟨(mem_filter.mp i.property).2,(refs i).2⟩⟩)
  obtain ⟨u,hu⟩ := active
  have row : freeCase k j l N x hj u z b w := (mem_filter.mp hu).2
  have price : freeRate j v (take j hj x.2) (time z b) w = frontUnit v false w.1.succ := by
    rw [freeRate,if_pos row.2.2,if_pos row.2.1]
    simp [frontUnit]
  rw [price]
  exact from_provider k l N x empty (atOne z (some b)) _ S v s d false j hj H w.1.succ c G L D n
    provider gate blocked nn (filter_subset _ _) live (fun i => (refs i).1) group

theorem forced_columns (z : Fin 11) (b : Fin 4) (m : Fin 6) :
    NearArc.Required k j s l c N d x S v hj L z b m
      (forcedRate j v (take j hj x.2) (time z b) m * (G/2048)^N.val) := by
  intro active H refs
  have group : Cohort k l N x (atOne z (some b)) (atOne z none)
      (L.filter (required k j l N x hj z b m)) true j hj H m.succ :=
    .inr (.inr (.inr ⟨rfl,z,b,m,rfl,rfl,rfl,fun i =>
      ⟨(mem_filter.mp i.property).2,(refs i).2⟩⟩))
  obtain ⟨u,hu⟩ := active
  have row : forceCase k j l N x hj u z b m := (mem_filter.mp hu).2
  have price : forcedRate j v (take j hj x.2) (time z b) m = frontUnit v true m.succ := by
    rw [forcedRate,if_pos row.2.2.1,baseRate,if_pos row.2.1]
    simp only [frontUnit,Bool.toNat_true,pow_one]
    ring
  rw [price]
  exact from_provider k l N x (atOne z (some b)) (atOne z none) _ S v s d true j hj H m.succ c G L D n
    provider gate blocked nn (filter_subset _ _) live (fun i => (refs i).1) group
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.waived_columns
#print axioms MarkerTerms.Menus.Book.Run.forced_columns
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
