import JointRepair
namespace Short2755.Primary.RepairsJoint
open Credit Windows Pooled Exit Continuation
set_option maxHeartbeats 90000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
-- Additional isolated round 12 charges. Units 2^-184.
def terminal : List (ℕ × ℕ × ℕ) := [
  (10, 11091625608332709222, 0),
  (11, 29171139389368415205, 0),
  (12, 71905704926131041508, 0),
  (13, 167778702543878308715, 0),
  (14, 373404031086308549990, 0),
  (15, 797483513454286794820, 132159417746850336173),
  (16, 1642398849095097245620, 267717370963539614072),
  (17, 3275155484962946379748, 525648341550235308026),
  (18, 6345168182029913504652, 1003633002854817872905),
  (19, 11977171267942541025404, 1868559950338213098450),
  (20, 22080406438198604584806, 3400248718273625562546),
  (21, 39836994883130676716809, 6059436587009685976106),
  (22, 70466893306770107575819, 10593203825661081074287),
  (23, 122391607300233691683733, 18195032682155504411416),
  (24, 209011998693291476235460, 30743717294602915289608),
  (25, 351377495369550308643161, 51161380473504895000911),
  (26, 582113004320991270568711, 83936535692873147173182),
  (27, 951240761037292167569319, 135889418126507988573187)]
def jointFraction : ℚ := 54785/10000

def endCost (w : Row) : ℚ :=
  ((splitWeights w).zipWith (fun v r =>
    v.1 * relative 0 r.1 r.2.1 + v.2 * relative 1 r.1 r.2.2) terminal).sum / 10^12

theorem terminalOrdered : terminal.map Prod.fst = Continuation.counts.map Prod.fst := by decide +kernel
theorem spare : jointFraction < 6 := by decide +kernel

theorem joined (w : Row) (hw : w ∈ tightTable) :
    Continuation.total w + increment w + endCost w ≤ jointFraction * selectM w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

-- The rest includes simultaneous repairs and other omitted histories.
def twoIsolated {w : Row} (hw : w ∈ tightTable) {price rest : ℚ}
    (bound : price ≤ (part false w).m + Continuation.total w + increment w + endCost w + rest)
    (nonneg : 0 ≤ Continuation.total w + increment w + endCost w + rest)
    (room : rest ≤ (6-jointFraction)*selectM w) :
    Credit.Cover price (part false w).m (part true w).m (one .equal) := by
  refine ⟨[], _, nonneg, ?_, ?_⟩
  · simp only [List.map_nil,List.sum_nil,add_zero]
    linarith only [bound]
  · simp only [List.map_nil,List.sum_nil,zero_add,one]
    have hc := joined w hw
    unfold selectM at hc room
    linarith only [hc,room]

#print axioms joined
#print axioms twoIsolated
end Short2755.Primary.RepairsJoint
