import PoolCharge
import Terminal
import PairTable
namespace Short2755.Primary.Shared
open Windows Coverage Credit RepairsJoint
set_option exponentiation.threshold 100000
set_option maxHeartbeats 90000000
set_option maxRecDepth 100000

def remaining (w : Row) : ℚ := 278/10000 * (part true w).m

theorem allocation (w : Row) (hw : w ∈ tightTable) :
    remaining w + PairJoint.bill w/(4*d .equal) ≤ active w ∧
    active w < increment w + endCost w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

structure InputsLeft (w : Row) (r : Raw) : Prop where
  mean : (r.norm 0).m ≤ (part false w).m + Continuation.total w +
    increment w + endCost w + (6-jointFraction)*Pooled.selectM w
  high : (r.norm 0).u ≤ (t w).u
  fire : (r.norm 0).f ≤ (t w).f
  heavy : 0 ≤ (r.norm 0).h ∧ (r.norm 0).h ≤ (r.norm 0).m
  lower : (r.norm 0).h ≤ payAll r
  combined : payAll r ≤ inactive w + PairJoint.bill w/(4*d .equal) + remaining w

theorem bridge {w : Row} (hw : w ∈ tightTable) {r : Raw} (h : InputsLeft w r) :
    Bounds w r := by
  refine ⟨?_,h.high,h.fire,h.heavy,h.lower,?_⟩
  · linarith only [joined w hw,h.mean]
  · unfold budget
    linarith only [h.combined,(allocation w hw).1]

theorem fromCounts (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (raw : Row → Raw) (inputs : ∀ w ∈ tightTable, InputsLeft w (raw w))
    (rates : ∀ w (_hw : w ∈ tightTable), w.lo ≤ q → q ≤ w.hi →
      Ready w (raw w) → ∀ data, momentsOK data w →
      ∃ t e : ℚ, p ≤ allowance * combined131 q t e ∧
        t ≤ tier*(q*tape131 .equal w)+2/2^160 ∧ e ≤ q*early131 w) :
    p ≤ q * (limit .equal/2^127) := by
  exact close q low high p raw (fun w hw => bridge hw (inputs w hw)) rates

#print axioms fromCounts
#print axioms allocation
#print axioms bridge
end Short2755.Primary.Shared
