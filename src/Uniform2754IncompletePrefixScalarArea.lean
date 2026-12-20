import Uniform2754IncompletePrefixScalarColumns
import Uniform2754IncompletePrefixAreaProduct
import Uniform2754IncompletePrefixAreaSwap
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
variable {h : ℕ}

def areaCost (d : ↥(catalog j k L q)) (v : Tilt q (j.val+1) h L)
    (R : Roots) (r : ℕ) (p x : ℚ) :=
  (1/2:ℚ)^(plan d).pattern.bits * (v.scale : ℚ) * p^(plain d).old.length *
    (Extra.base p (v.marked R r x) (slotsHere L h) *
      Extra.bumps p (v.marked R r x) (flat d) (slotsHere L h) (plain d).old)

theorem scalarArea (hn : 0 < q) (early : j.val < 34)
    (M : ℕ → ℚ≥0) (p : ℚ≥0) (hp : 0 < p) (stored : Stored j k hn M)
    (v : Tilt q (j.val+1) h L) (R : Roots) (r : ℕ) {x : ℚ} (hx : 0 < x)
    (b : Outline → ℚ)
    (cap : ∀ d : ↥(catalog j k L q), areaCost d v R r p x ≤ b (outline (plan d))) :
    areaSum j k L q v R r ≤
      2 * (premium M q 0 p : ℚ) * (∑ o ∈ outlines j k L q, b o) / x^r := by
  rw [le_div_iff₀ (pow_pos hx r),mul_comm (areaSum ..),areaSwap,mul_sum]
  refine outlineTotal hn early _ (fun d => mul_nonneg (pow_nonneg hx.le _)
    (flatBillNN d v R r)) _ ?_
  intro d
  have lim := areaProduct _ M p hp stored.bound d v R r hx.le
  have cost := mul_le_mul_of_nonneg_left (cap d)
    (show 0 ≤ 2 * (premium M q 0 p : ℚ) by positivity)
  simp only [factor,outline]
  refine (mul_le_mul_of_nonneg_left lim (by positivity)).trans (le_trans ?_ cost)
  exact le_of_eq (by unfold areaCost; ring)

#print axioms scalarArea
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
