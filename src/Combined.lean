import PairGuard
import Tilt
import Buckets
import Shifted
namespace Short2755.Primary.Grid.Join.CoverageSplit.Rare
open ShrincsGolfCandidate.CodeW Finset Shared Windows Credit Coverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

-- The pair estimate pays for the entire top. The other two include
-- a common threshold payment. Every branch uses the same restored bill.
def best (pick : Tilt.Pick) (l : Labelled) :=
  min (Joint.jointBill l)
    (min (Tilt.mixed pick l)
      (Tilt.cutoff * lightBill l + min (Tilt.leftover pick l) (Fractional.tail pick l)))

theorem choice {a b c r : ℚ} (x : a ≤ b + r) (y : a ≤ c + r) : a ≤ min b c + r := by
  rw [← min_add_add_right]; exact le_min x y

theorem deduct {a b c r t : ℚ} (x : a ≤ t + b + r) (y : a ≤ t + c + r) : a ≤ t + min b c + r := by
  rw [← min_add_add_left]; exact choice x y

theorem bestRow (pick : Tilt.Pick) (l : Labelled) :
    detailed l ≤ best pick l + restored l := by
  exact choice (Joint.jointRow l) (choice (Tilt.mixSafe pick l)
    (deduct (Tilt.splitSafe pick l) (Fractional.discounted pick l)))

theorem bestRows (a : Plan) (pick : Tilt.Pick) :
    a.rows ≤ a.sumBill (best pick) + a.sumBill restored := by
  simp only [Plan.rows,Plan.sumBill,Finset.sum_map_toList,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun H _ => bestRow pick (a.label i H)

theorem pay {w : Row} (hw : w ∈ tightTable) (a : Plan) (pick : Tilt.Pick)
    {base left : ℤ} (option : (base,left) ∈ schedule w) (booked : ℚ)
    (fixed : booked ≤ (base:ℚ)/10^9 * (part true w).m)
    (remaining : a.sumBill (best pick) + a.sumBill restored + a.extra - booked ≤
      (left:ℚ)/10^9 * (part true w).m) :
    a.rows ≤ Flex.active w - a.extra := by
  have h := funds hw option fixed remaining
  linarith only [h,bestRows a pick]

#print axioms pay
end
end Short2755.Primary.Grid.Join.CoverageSplit.Rare
