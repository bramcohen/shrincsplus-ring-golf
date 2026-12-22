import Uniform2754LightTraceTests

/-! UNTESTED. One shared sweep for the six stage tests. `(List.range 6).all z.test` evaluates `z.state j` afresh for
each `j`, which repeats the earlier rank steps. `sweepAux z f n W` runs `f` tests from stage `n` on the occupancy `W`
and passes `clip z.late (z.rank n W)` to the next stage, so each state is evaluated once. `sweepAux_tests` proves by
direct induction that a true sweep from `W = z.state n` makes every test `z.test (n + j)` with `j < f` true (no list
lemmas); `tests_of_sweep` and `TraceRows.ofSweep` use a single `sweepAux z 6 0 root` check instead of the six
separate tests. No `sorry`. -/
namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light

/-- Run `f` stage tests from stage `n`, carrying the state forward. -/
def sweepAux (z : Setup) : Nat → Nat → Occupancy → Bool
  | 0, _, _ => true
  | f+1, n, W =>
    guards z.q (Setup.age z.u n).1 (Setup.age z.u n).2 W (bounds (z.stage n)) &&
      sweepAux z f (n+1) (clip z.late (z.rank n W))

theorem sweepAux_tests (z : Setup) (f n : Nat) (h : sweepAux z f n (z.state n) = true) :
    ∀ j, j < f → z.test (n+j) = true := by
  induction f generalizing n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ f ih =>
    have e : z.state (n+1) = clip z.late (z.rank n (z.state n)) := rfl
    simp only [sweepAux, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [← e] at h2
    intro j hj
    cases j with
    | zero => exact h1
    | succ j =>
      have := ih (n+1) h2 j (by omega)
      rwa [show n+1+j = n+(j+1) by omega] at this

theorem tests_of_sweep (z : Setup) (h : sweepAux z 6 0 (z.state 0) = true) :
    ∀ j, j < 6 → z.test j = true := by
  intro j hj
  have := sweepAux_tests z 6 0 h j hj
  rwa [Nat.zero_add] at this

def TraceRows.ofSweep (z : Setup) (h : sweepAux z 6 0 (z.state 0) = true) : TraceRows z :=
  TraceRows.ofTests z (tests_of_sweep z h)

theorem TraceRows.ofSweep_ordinary (z : Setup) (h : sweepAux z 6 0 (z.state 0) = true) (k b x : Nat) :
    (TraceRows.ofSweep z h).ordinary k b x = z.state (b-1) k x :=
  TraceRows.ofTests_ordinary z (tests_of_sweep z h) k b x

#print axioms sweepAux_tests
#print axioms TraceRows.ofSweep_ordinary
end Uniform2754.LightNumericBill
