import Uniform2754IncompletePrefixGroupedArea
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
variable {h : ℕ}

theorem areaSwap (j : Fin 44) (k : Fin 3) (L q : ℕ) (v : Tilt q (j.val+1) h L)
    (R : Roots) (r : ℕ) (x : ℚ) :
    x^r * areaSum j k L q v R r =
      grouped (fun d : ↥(Layout.catalog j k L q) => x^r * v.bill R (flat d) r) := by
  simp only [areaSum,grouped,Tilt.bill,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun s _ => ?_
  ring

theorem flatBillNN (d : ↥(Layout.catalog j k L q)) (v : Tilt q (j.val+1) h L)
    (R : Roots) (r : ℕ) : 0 ≤ v.bill R (flat d) r := by
  refine sum_nonneg fun s _ => mul_nonneg (mul_nonneg (by positivity) (flatColumnNN d s)) ?_
  unfold spotMarks
  exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => by unfold labelPrice; positivity

#print axioms areaSwap
#print axioms flatBillNN
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
