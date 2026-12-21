import Uniform2754IncompleteSideNumbers

namespace Uniform2754.SideEval
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Left stop 2043, leaving length five and an empty right trail. -/
theorem sample2043 : side 0 5 7 6 1 4 2043 (2^256) =
    654921871268591292749844007384830134873082838408343990840845720 := by
  decide +kernel

#print axioms sample2043
end Uniform2754.SideEval
