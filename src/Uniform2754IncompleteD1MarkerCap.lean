import Uniform2754IncompleteD1ThreeNodes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

set_option exponentiation.threshold 4096
variable {t q m : ℕ}

def nodeDot (A : Row t) (q : ℕ) (route : Allowed t) (z : ℕ → ℕ → ℚ≥0) :=
  ∑ r ∈ range (q+1), rate A.windows A.roots A.rho q t r route.val * chord Terminal.grid r (z r)

theorem Bill.markerCap (p : Bill t q m) (M : ℕ → ℚ≥0) (L c b : ℕ) (route : Allowed t)
    (pos : 0 < c) (hb : Secondary.height t L = b+1)
    (same : ∀ j < b, p.path L c (j+1) = route)
    (low high : ℕ → ℕ → ℚ≥0)
    (lower : ∀ r ≤ q, ThreeNodes L b (markerGap q t L b) c r false (low r))
    (upper : ∀ r ≤ q, ThreeNodes L (b+1) (markerGap q t L (b+1)) c r true (high r))
    (v : ℕ)
    (fits : (nodeDot (p.plan.row M) q route low +
      trim * nodeDot (p.plan.row M) q (p.path L c (b+1)) high) * 2^96 ≤ trim * v) :
    p.marker M L c * 2^96 ≤ v := by
  have lowerDot : (p.plan.row M).dot q (wholeLevel q L c b route) ≤
      nodeDot (p.plan.row M) q route low := by
    apply sum_le_sum
    intro r hr
    exact mul_le_mul_of_nonneg_left (lower r (Nat.le_of_lt_succ (mem_range.mp hr))).chordBound zero_le
  have upperDot : (p.plan.row M).dot q (exactLevel q L c (b+1) (p.path L c (b+1))) ≤
      nodeDot (p.plan.row M) q (p.path L c (b+1)) high := by
    apply sum_le_sum
    intro r hr
    exact mul_le_mul_of_nonneg_left (upper r (Nat.le_of_lt_succ (mem_range.mp hr))).chordBound zero_le
  apply le_of_mul_le_mul_left _ (by norm_num [trim] : 0 < trim)
  rw [← mul_assoc]
  have h := (p.groupedMarker M L c b route pos hb same).trans
    (add_le_add lowerDot (mul_le_mul_of_nonneg_left upperDot zero_le))
  exact (mul_le_mul_of_nonneg_right h zero_le).trans fits

#print axioms Bill.markerCap
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
