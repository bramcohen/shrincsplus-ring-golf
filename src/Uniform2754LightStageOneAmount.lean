import Uniform2754LightMiddleAmount
import Uniform2754LightSixSparse
import Uniform2754LightTraceRows

/-! UNTESTED. Stage one of `middleAmount` over the sparse initial support. `middleAmount_one` is `sixAmount_stage_one` for
`middleAmount u 1` when the ordinary count is `Setup.state 0`: the ordinary part is the three sums over `k`, `x`, `a` of the
single `y = z = c = t = 0` term and the shared wild summand is the same amount with no ordinary count. `traceRows_one_sparse`
discharges the sparsity for the ordinary rows of a `TraceRows` (via `ordinary_eq` at `b = 1` and `state_zero_ord_sparse`). No `sorry`. -/
namespace Uniform2754.LightInteriorFixed
open Uniform2754.LightCost Uniform2754.LightSixAmount

theorem middleAmount_one (u : Nat) (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (wild : Nat → Nat)
    (base tag : Nat → Nat → Nat → Nat)
    (ho : ∀ k x y z a c t, (y ≠ 0 ∨ z ≠ 0 ∨ c ≠ 0 ∨ t ≠ 0) → ord k x y z a c t = 0) :
    middleAmount u 1 ord wild base tag =
      sumTo (fun k => sumTo (fun x => sumTo (fun a => ord k x 0 0 a 0 0 *
          foldedStage u 1 false false k x 0 0 0 0 (stepPrice 3 (storedMenu base tag (6-1)) k x 0 0 a 0 0))
        (if x == 0 then 1 else 2)) (4-k)) 4 +
      middleAmount u 1 (fun _ _ _ _ _ _ _ => 0) wild base tag := by
  unfold middleAmount
  exact sixAmount_stage_one 3 ord wild _ ho

theorem traceRows_one_sparse {s : WarmCore.Intake.Light.Setup}
    (r : Uniform2754.LightNumericBill.TraceRows s) :
    ∀ k x y z a c t, (y ≠ 0 ∨ z ≠ 0 ∨ c ≠ 0 ∨ t ≠ 0) → r.ordinary k 1 x y z a c t = 0 := by
  intro k x y z a c t h
  rw [Uniform2754.LightNumericBill.TraceRows.ordinary_eq]
  exact state_zero_ord_sparse s k x y z a c t h

#print axioms middleAmount_one
#print axioms traceRows_one_sparse
end Uniform2754.LightInteriorFixed
