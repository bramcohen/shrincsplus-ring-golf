import Uniform2754ChainRadiusProofJointShiftGuardFull
namespace Alias29.PairLite
set_option maxHeartbeats 72000000
set_option maxRecDepth 18000
theorem full00 : fullCheck 16 0 28 = true := by decide +kernel
theorem full10 : fullCheck 16 1 28 = true := by decide +kernel
theorem full20 : fullCheck 32 1 28 = true := by decide +kernel
theorem full30 : fullCheck 64 1 28 = true := by decide +kernel
#print axioms full30
end Alias29.PairLite
