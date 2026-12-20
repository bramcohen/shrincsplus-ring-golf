import Uniform2754IncompletePrefixRestricted
import Uniform2754IncompletePrefixReplayTotal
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
local instance : DecidableEq Outline := Classical.decEq _

def billPairs (m q : ℕ) (w : Outline → ℚ) (y : ℤ) (ab : List Spot × List Spot) :=
  ∑ s ∈ permitted q y ab, activePrice m w (built y ab s)

theorem pricedBound (m q L : ℕ) (w : Outline → ℚ) (nn : ∀ o, 0 ≤ w o) :
    ∑ o ∈ reduced m q L, w o ≤
      ∑ y ∈ Icc (0:ℤ) (2048-L), ∑ ab ∈ routePairs q L y, billPairs m q w y ab := by
  have pos (o) : 0 ≤ activePrice m w o := by
    unfold activePrice
    split
    · exact nn _
    exact le_rfl
  rw [reduced,sum_filter]
  change ∑ o ∈ priced q L, activePrice m w o ≤ _
  unfold priced
  refine (unionBound _ _ pos).trans (sum_le_sum fun y _ => ?_)
  refine (unionBound _ _ pos).trans (sum_le_sum fun ab _ => ?_)
  exact imageBound _ _ pos



theorem reducedSides (m q L : ℕ) (w : Outline → ℚ) (nn : ∀ o, 0 ≤ w o)
    (a b : ℤ → List Spot → ℚ) (ha : ∀ y u, 0 ≤ a y u) (hb : ∀ y u, 0 ≤ b y u)
    (A B : ℤ → ℚ) (pos : ∀ y, 0 ≤ B y)
    (left : ∀ y, ∑ u ∈ leftSide L (q+2) y, a y u ≤ A y)
    (right : ∀ y n, n ≤ q+2 → ∑ v ∈ rightSide L n y, b y v ≤ B y)
    (cap : ∀ y ∈ Icc (0:ℤ) (2048-L), ∀ u ∈ leftSide L (q+2) y,
      ∀ v ∈ rightSide L (q+2-u.length) y, (u++v).Nodup →
        billPairs m q w y (u,v) ≤ a y u * b y v) :
    ∑ o ∈ reduced m q L, w o ≤ ∑ y ∈ Icc (0:ℤ) (2048-L), A y * B y := by
  refine (pricedBound m q L w nn).trans (sum_le_sum fun y hy => ?_)
  refine sideProduct q L y _ ?_ _ _ (ha y) (hb y) (pos y) (left y) (right y) (cap y hy)
  intro ab
  refine sum_nonneg fun s _ => ?_
  unfold activePrice
  split
  · exact nn _
  exact le_rfl

theorem reducedTotal (m q L : ℕ) (w : Outline → ℚ) (nn : ∀ o, 0 ≤ w o)
    (p r : ℤ → Spot → ℚ) (hp : ∀ y z, 0 ≤ p y z) (hr : ∀ y z, 0 ≤ r y z)
    (cap : ∀ y ∈ Icc (0:ℤ) (2048-L), ∀ u ∈ leftSide L (q+2) y,
      ∀ v ∈ rightSide L (q+2-u.length) y, (u++v).Nodup →
        billPairs m q w y (u,v) ≤ trailCost (p y) u * trailCost (r y) v) :
    ∑ o ∈ reduced m q L, w o ≤
      ∑ y ∈ Icc (0:ℤ) (2048-L), leftBill q L p y * rightBill q L r y := by
  refine reducedSides m q L w nn (fun y => trailCost (p y)) (fun y => trailCost (r y))
    (fun y => trailNN _ (hp y)) (fun y => trailNN _ (hr y))
    (leftBill q L p) (rightBill q L r) ?_ ?_ ?_ cap
  · intro y
    exact replayNN _ _ _ _ _ (hr y) _ _ _
  · intro y
    exact replaySide _ _ _ _ _ (hp y) _ _ _
  intro y n le
  unfold rightSide rightBill
  exact (replaySide _ _ _ _ _ (hr y) _ _ _).trans (replayMono _ _ _ _ _ (hr y) _ _ le)

#print axioms reducedTotal
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
