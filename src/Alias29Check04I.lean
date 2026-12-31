import Alias29SizeTest
namespace Alias29.Integer.Alias29Check04
set_option maxRecDepth 75000
set_option maxHeartbeats 95000000
set_option exponentiation.threshold 1400000
theorem size1u16 : shapeSafe 4 10 (phase 16 4 1) := by
 decide +kernel
theorem size2u16 : shapeSafe 4 9 (phase 16 4 2) := by
 decide +kernel
theorem size3u16 : shapeSafe 4 8 (phase 16 4 3) := by
 decide +kernel
theorem size4u16 : shapeSafe 4 7 (phase 16 4 4) := by
 decide +kernel
theorem size5u16 : shapeSafe 4 6 (phase 16 4 5) := by
 decide +kernel
theorem size6u16 : shapeSafe 4 5 (phase 16 4 6) := by
 decide +kernel
theorem size7u16 : shapeSafe 4 4 (phase 16 4 7) := by
 decide +kernel
theorem size8u16 : shapeSafe 4 3 (phase 16 4 8) := by
 decide +kernel
theorem size9u16 : shapeSafe 4 2 (phase 16 4 9) := by
 decide +kernel
theorem size10u16 : shapeSafe 4 1 (phase 16 4 10) := by
 decide +kernel
theorem size10u32 : shapeSafe 4 1 (phase 32 4 10) := by
 decide +kernel
theorem size10u64 : shapeSafe 4 1 (phase 64 4 10) := by
 decide +kernel
end Alias29.Integer.Alias29Check04
