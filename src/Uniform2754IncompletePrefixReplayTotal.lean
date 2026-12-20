import Uniform2754IncompletePrefixSideBudget
import Uniform2754IncompletePrefixSideSum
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
namespace Stem.Layout

def leftBill (q L : ℕ) (p : ℤ → Spot → ℚ) (y : ℤ) :=
  sideReplay (intervals.side y) (slotsHere 1 11) ((L:ℤ)-1) y (p y) (q+2) (-1) 0

def rightBill (q L : ℕ) (p : ℤ → Spot → ℚ) (y : ℤ) :=
  sideReplay ((intervals.flip 2048).side (2048-y-L)) (slotsHere 1 11) L (2048-y-L)
    (p y) (q+2) (-1) 0

theorem replayTotal (m q L : ℕ) (w : Outline → ℚ) (nn : ∀ o, 0 ≤ w o)
    (p r : ℤ → Spot → ℚ) (hp : ∀ y z, 0 ≤ p y z) (hr : ∀ y z, 0 ≤ r y z)
    (cap : ∀ y ∈ Icc (0:ℤ) (2048-L), ∀ u ∈ leftSide L (q+2) y,
      ∀ v ∈ rightSide L (q+2-u.length) y, (u++v).Nodup →
        pairCost m q w y (u,v) ≤ trailCost (p y) u * trailCost (r y) v) :
    ∑ o ∈ supported m q L, w o ≤
      ∑ y ∈ Icc (0:ℤ) (2048-L), leftBill q L p y * rightBill q L r y := by
  refine sideSum m q L w nn (fun y => trailCost (p y)) (fun y => trailCost (r y))
    (fun y => trailNN _ (hp y)) (fun y => trailNN _ (hr y))
    (leftBill q L p) (rightBill q L r) ?_ ?_ ?_ cap
  · intro y
    exact replayNN _ _ _ _ _ (hr y) _ _ _
  · intro y
    exact replaySide _ _ _ _ _ (hp y) _ _ _
  intro y n le
  unfold rightSide rightBill
  exact (replaySide _ _ _ _ _ (hr y) _ _ _).trans (replayMono _ _ _ _ _ (hr y) _ _ le)

#print axioms replayTotal
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
