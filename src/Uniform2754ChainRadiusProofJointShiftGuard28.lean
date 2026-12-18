import Uniform2754ChainRadiusProofJointShiftGuard
namespace Alias29.PairLite
set_option maxHeartbeats 32000000
set_option maxRecDepth 18000

theorem guard28Class0 : radiusCheck 16 0 8 = true := by decide +kernel
theorem guard28Class1 : radiusCheck 16 1 8 = true := by decide +kernel
theorem guard28Class2 : radiusCheck 32 1 8 = true := by decide +kernel
theorem guard28Class3 : radiusCheck 64 1 8 = true := by decide +kernel
theorem guard28Class4 : radiusCheck 16 2 8 = true := by decide +kernel
#print axioms guard28Class4
end Alias29.PairLite
