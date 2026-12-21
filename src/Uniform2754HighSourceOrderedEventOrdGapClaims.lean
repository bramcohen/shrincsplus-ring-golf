import Uniform2754HighSourceOrderedEventOrdGapSaturation

/-! At the last projected step, at most two children require
a designated supplier among the incoming hidden requests. -/
namespace Uniform2754.GapTransfer.Claims
noncomputable section

inductive Demand where
  | neither
  | single
  | both

open Demand

/-- H pays for an unassigned request, J for one assigned at least
one child. There are n+2 incoming requests. Two designated children
can be sent to one request or to two distinct requests. -/
def cost (n : ℕ) (H J : ℝ) : Demand → ℝ
  | neither => H ^ (n+2)
  | single => (n+2 : ℝ) * J * H ^ (n+1)
  | both => (n+2 : ℝ) * J * H ^ (n+1) +
      (n+2 : ℝ) * (n+1 : ℝ) * J^2 * H^n

def pairs (n : ℕ) : ℝ := (n+2 : ℝ) * (n+1 : ℝ) / 2

theorem reduce (n : ℕ) {H J : ℝ} (hh : 0 ≤ H) (hj : 0 ≤ J) (d : Demand) :
    cost n H J d ≤ pairs n * H^n * cost 0 H J d := by
  cases d <;> rw [← sub_nonneg] <;>
    simp only [cost,pairs,Nat.cast_zero,pow_add,pow_zero,pow_one] <;>
    ring_nf <;> positivity

#print axioms reduce
end
end Uniform2754.GapTransfer.Claims
