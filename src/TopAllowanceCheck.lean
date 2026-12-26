import TopAllowanceRoot
import TopAllowanceRows

/-! Check the root allowance on the two generated child sheets. -/
namespace Uniform2752.Top.Allowance

set_option maxRecDepth 90000
set_option maxHeartbeats 55000000
set_option Elab.async false

theorem root_checked : rootFits (sheet west) (sheet east) := by
  unfold rootFits
  decide +kernel

#print axioms root_checked
end Uniform2752.Top.Allowance
