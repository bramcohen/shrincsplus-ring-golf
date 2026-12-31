import Alias29SizeTest
namespace Alias29.Integer.Alias29Check05
set_option maxRecDepth 75000
set_option maxHeartbeats 95000000
set_option exponentiation.threshold 1400000
theorem size1u16 : shapeSafe 5 10 (phase 16 5 1) := by
  decide +kernel
theorem size2u16 : shapeSafe 5 9 (phase 16 5 2) := by
  decide +kernel
theorem size3u16 : shapeSafe 5 8 (phase 16 5 3) := by
  decide +kernel
theorem size4u16 : shapeSafe 5 7 (phase 16 5 4) := by
  decide +kernel
theorem size5u16 : shapeSafe 5 6 (phase 16 5 5) := by
  decide +kernel
theorem size6u16 : shapeSafe 5 5 (phase 16 5 6) := by
  decide +kernel
theorem size7u16 : shapeSafe 5 4 (phase 16 5 7) := by
  decide +kernel
theorem size8u16 : shapeSafe 5 3 (phase 16 5 8) := by
  decide +kernel
theorem size9u16 : shapeSafe 5 2 (phase 16 5 9) := by
  decide +kernel
theorem size10u16 : shapeSafe 5 1 (phase 16 5 10) := by
  decide +kernel
theorem size10u32 : shapeSafe 5 1 (phase 32 5 10) := by
  decide +kernel
theorem size10u64 : shapeSafe 5 1 (phase 64 5 10) := by
  decide +kernel
theorem sizeAll : (shapeSafe 5 10 (phase 16 5 1)) ∧ (shapeSafe 5 9 (phase 16 5 2)) ∧ (shapeSafe 5 8 (phase 16 5 3)) ∧ (shapeSafe 5 7 (phase 16 5 4)) ∧ (shapeSafe 5 6 (phase 16 5 5)) ∧ (shapeSafe 5 5 (phase 16 5 6)) ∧ (shapeSafe 5 4 (phase 16 5 7)) ∧ (shapeSafe 5 3 (phase 16 5 8)) ∧ (shapeSafe 5 2 (phase 16 5 9)) ∧ (shapeSafe 5 1 (phase 16 5 10)) ∧ (shapeSafe 5 1 (phase 32 5 10)) ∧ (shapeSafe 5 1 (phase 64 5 10)) :=
  ⟨size1u16,size2u16,size3u16,size4u16,size5u16,size6u16,size7u16,size8u16,size9u16,size10u16,size10u32,size10u64⟩
#print axioms sizeAll
end Alias29.Integer.Alias29Check05

-- probe untimed40 1231
