import Uniform2754LightTraceRows

/-! UNTESTED. `TraceRows.ofTests`: when the six stage tests of a setup pass, its trace rows are its own states and debts,
`seen j = z.state j` and `debt j = z.old j`, with no cache. This is the case where no saved stream exists. No `sorry`. -/
namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light

def TraceRows.ofTests (z : Setup) (h : ∀ j, j < 6 → z.test j = true) : TraceRows z where
  seen := fun j => z.state j.val
  debt := fun j => z.old j.val
  valid := fun j => ⟨fun i hi => h i (by have := j.isLt; omega), rfl, rfl⟩

theorem TraceRows.ofTests_ordinary (z : Setup) (h : ∀ j, j < 6 → z.test j = true) (k b x : Nat) :
    (TraceRows.ofTests z h).ordinary k b x = z.state (b-1) k x :=
  (TraceRows.ofTests z h).ordinary_eq k b x

#print axioms TraceRows.ofTests_ordinary
end Uniform2754.LightNumericBill
