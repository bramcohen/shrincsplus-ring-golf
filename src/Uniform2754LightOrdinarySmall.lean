import Uniform2754LightTraceRows

/-! UNTESTED. For the load-three support `q = 3` every ordinary column has `k + x <= 3`, so the clip of `TraceRows.ordinary`
(columns with `k + x` above nine and `1 < b`) never fires. `ordinary_small` removes it: for `k + x <= 9` the column is read
directly from the saved occupancy, or from the uncached state when `b - 1` is past the saved range. `ordinary_three` is the
case `k + x <= 3`, so each cell of `sixAmount 3` reads its row with no clip test. No `sorry`. -/
namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light Uniform2754.LightCountBill

namespace TraceRows
variable {z : Setup}

theorem ordinary_small (r : TraceRows z) (k b x : Nat) (h : k + x ≤ 9) :
    r.ordinary k b x = if h : b-1 < 7 then r.seen ⟨b-1,h⟩ k x else z.state (b-1) k x := by
  unfold ordinary
  rw [if_neg (fun hh => absurd hh.2 (by omega))]

theorem ordinary_three (r : TraceRows z) (k b x : Nat) (h : k + x ≤ 3) :
    r.ordinary k b x = if h : b-1 < 7 then r.seen ⟨b-1,h⟩ k x else z.state (b-1) k x :=
  ordinary_small r k b x (by omega)

#print axioms ordinary_small
#print axioms ordinary_three
end TraceRows
end Uniform2754.LightNumericBill
