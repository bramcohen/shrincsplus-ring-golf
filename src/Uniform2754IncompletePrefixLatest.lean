import Uniform2754IncompletePrefixSchedule
import Uniform2754HighSourceOrbitFirstLatest
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
variable {xs : OrbitLimits.Demand q} {A : Family q} {r : Ticket} {i : Fin q}

def stopDate (j : Fin 44) (xs : OrbitLimits.Demand q) (i : Fin q) :=
  j.val+1+(latest xs i).i

theorem stopped (early : ∀ z ∈ xs, z.i < 11) (i : Fin q) :
    stopDate j xs i ≤ j.val+1+11 := by
  by_cases h : i ∈ Uniform2754.HighSource.names xs
  · exact Nat.add_le_add_left (early _ (latestSpec xs h).1).le _
  simp [stopDate,latest,h]

theorem release (time : j.val+1+11 ≤ 46) (early : ∀ z ∈ xs, z.i < 11)
    (known : ∀ i, Exposed k (j.val+1) (A i)) (i : Fin q) :
    Exposed k (stopDate j xs i) (markedHistory A xs k r j.val i) := by
  refine ((known i).later (Nat.le_add_right _ _)).both ?_
  intro v hv m x b hx z hz e
  have own : i ∈ Uniform2754.HighSource.names xs := (nameMembership xs i).mpr (e ▸ owns hz)
  have bound := (latestSpec xs own).2.2 z hz e
  have hi := early z hz
  unfold matchesAt
  rw [Wide.start k x v b (by omega) (by omega)]
  exact hx z hz e

theorem pinned (own : i ∈ Uniform2754.HighSource.names xs) {x y : Ticket}
    (hx : markedHistory A xs k r j.val i x) (hy : markedHistory A xs k r j.val i y) :
    (Event.path k x).site (stopDate j xs i) = (Event.path k y).site (stopDate j xs i) := by
  obtain ⟨m,e,_⟩ := latestSpec xs own
  have a := hx.2 _ m e
  have b := hy.2 _ m e
  unfold matchesAt at a b
  exact FrameOf.siteUnique a b

#print axioms stopped
#print axioms release
#print axioms pinned
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
