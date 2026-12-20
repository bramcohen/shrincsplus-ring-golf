import Uniform2754IncompletePrefixEnumerateBound
import Uniform2754IncompletePrefixSideProduct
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

theorem sideSum (m q L : ℕ) (w : Outline → ℚ) (nn : ∀ o, 0 ≤ w o)
    (a b : ℤ → List Spot → ℚ) (ha : ∀ y u, 0 ≤ a y u) (hb : ∀ y u, 0 ≤ b y u)
    (A B : ℤ → ℚ) (pos : ∀ y, 0 ≤ B y)
    (left : ∀ y, ∑ u ∈ leftSide L (q+2) y, a y u ≤ A y)
    (right : ∀ y n, n ≤ q+2 → ∑ v ∈ rightSide L n y, b y v ≤ B y)
    (cap : ∀ y ∈ Icc (0:ℤ) (2048-L), ∀ u ∈ leftSide L (q+2) y,
      ∀ v ∈ rightSide L (q+2-u.length) y, (u++v).Nodup →
        pairCost m q w y (u,v) ≤ a y u * b y v) :
    ∑ o ∈ supported m q L, w o ≤ ∑ y ∈ Icc (0:ℤ) (2048-L), A y * B y := by
  refine (enumerateBound m q L w nn).trans (sum_le_sum fun y hy => ?_)
  refine sideProduct q L y _ ?_ _ _ (ha y) (hb y) (pos y) (left y) (right y) (cap y hy)
  intro ab
  refine sum_nonneg fun s _ => ?_
  unfold activePrice
  split
  · exact nn _
  exact le_rfl

#print axioms sideSum
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
