import DirectTable
namespace Short2755.Primary.RepairsJoint
open Credit Windows Pooled Exit Continuation
set_option maxHeartbeats 60000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

-- External upper charges in units of 2^-184.
def additions : List (ℕ × ℕ × ℕ) := [
  (10, 5000467896653013349, 0),
  (11, 11098986962284267644, 0),
  (12, 23455964392224816231, 0),
  (13, 47545217041697632719, 0),
  (14, 92977045959713347663, 0),
  (15, 176210047413343339003, 29247652367920013966),
  (16, 324847269479663350459, 53040835942147869777),
  (17, 584257914386518518187, 93933128766863415894),
  (18, 1027840803934879838705, 162848741830895094317),
  (19, 1772323669341635196062, 276923441148383416740),
  (20, 3001084118373323639040, 462739980604643413843),
  (21, 4997545695335517850261, 760911817856784346667),
  (22, 8196562668697146785844, 1232895825821802324660),
  (23, 13253958258634296838598, 1970626563751930732715),
  (24, 21154521623836033388671, 3110264898632541163210),
  (25, 33360205866681531315646, 4851752997915116997431),
  (26, 52009584044840630193828, 7485886184465672791653),
  (27, 80235158692724588102214, 11431948727919116633343)]
def extra : ℚ := 644/10000

def increment (w : Row) : ℚ :=
  ((splitWeights w).zipWith (fun v r =>
    v.1 * relative 0 r.1 r.2.1 + v.2 * relative 1 r.1 r.2.2) additions).sum / 10^12

theorem ordered : additions.map Prod.fst = Continuation.counts.map Prod.fst := by decide +kernel
theorem remainingPositive : fraction + extra < 6 := by decide +kernel

theorem bounded (w : Row) (hw : w ∈ tightTable) :
    increment w ≤ extra * selectM w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def repairedMean {w : Row} (hw : w ∈ tightTable) {price rest : ℚ}
    (bound : price ≤ (part false w).m + Continuation.total w + increment w + rest)
    (nonneg : 0 ≤ Continuation.total w + (increment w + rest))
    (room : rest ≤ (6-fraction-extra)*selectM w) :
    Credit.Cover price (part false w).m (part true w).m (one .equal) := by
  apply equalMean hw _ nonneg
  · linarith only [room, bounded w hw]
  · linarith only [bound]

#print axioms bounded
#print axioms repairedMean
end Short2755.Primary.RepairsJoint
