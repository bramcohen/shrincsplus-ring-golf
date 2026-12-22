import Uniform2754LightTraceTests

/-! UNTESTED. One shared sweep for the six stage tests. `(List.range 6).all z.test` evaluates `z.state j` afresh for
each `j`, which repeats the earlier rank steps. `sweepAux z f n W` runs `f` tests from stage `n` on the occupancy `W`
and passes `clip z.late (z.rank n W)` to the next stage, so each state is evaluated once. `sweepAux_eq` proves it equals
the `all` of the tests from `W = z.state n`; `tests_of_sweep` and `TraceRows.ofSweep` use a single `sweepAux z 6 0 root`
check instead of the six separate tests. No `sorry`. -/
namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light

/-- Run `f` stage tests from stage `n`, carrying the state forward. -/
def sweepAux (z : Setup) : Nat → Nat → Occupancy → Bool
  | 0, _, _ => true
  | f+1, n, W =>
    guards z.q (Setup.age z.u n).1 (Setup.age z.u n).2 W (bounds (z.stage n)) &&
      sweepAux z f (n+1) (clip z.late (z.rank n W))

theorem sweepAux_eq (z : Setup) (f n : Nat) :
    sweepAux z f n (z.state n) = (List.range' n f).all z.test := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    have e : z.state (n+1) = clip z.late (z.rank n (z.state n)) := rfl
    show (_ && sweepAux z f (n+1) (clip z.late (z.rank n (z.state n)))) = _
    rw [← e, ih (n+1)]
    rfl

theorem sweep_six (z : Setup) :
    (List.range 6).all z.test = sweepAux z 6 0 (z.state 0) := by
  rw [sweepAux_eq, List.range_eq_range']

theorem tests_of_sweep (z : Setup) (h : sweepAux z 6 0 (z.state 0) = true) :
    ∀ j, j < 6 → z.test j = true := by
  rw [← sweep_six] at h
  intro j hj
  exact List.all_eq_true.mp h j (List.mem_range.mpr hj)

def TraceRows.ofSweep (z : Setup) (h : sweepAux z 6 0 (z.state 0) = true) : TraceRows z :=
  TraceRows.ofTests z (tests_of_sweep z h)

theorem TraceRows.ofSweep_ordinary (z : Setup) (h : sweepAux z 6 0 (z.state 0) = true) (k b x : Nat) :
    (TraceRows.ofSweep z h).ordinary k b x = z.state (b-1) k x :=
  TraceRows.ofTests_ordinary z (tests_of_sweep z h) k b x

#print axioms sweepAux_eq
#print axioms TraceRows.ofSweep_ordinary
end Uniform2754.LightNumericBill
