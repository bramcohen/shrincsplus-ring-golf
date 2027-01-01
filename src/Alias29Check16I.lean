import Alias29SizeTest
import Alias29Check16G
namespace Alias29.Integer.Alias29Check16
set_option maxRecDepth 75000
set_option maxHeartbeats 95000000
set_option exponentiation.threshold 1400000
theorem size1u16 : shapeSafe 16 10 (phase 16 16 1) ∧ singleSafe 16 (uniform 16 16 1) := by
  rw [←s1.C,←s1.V]
  decide +kernel
theorem size2u16 : shapeSafe 16 9 (phase 16 16 2) ∧ singleSafe 16 (uniform 16 16 2) := by
  rw [←s2.C,←s2.V]
  decide +kernel
theorem size3u16 : shapeSafe 16 8 (phase 16 16 3) ∧ singleSafe 16 (uniform 16 16 3) := by
  rw [←s3.C,←s3.V]
  decide +kernel
theorem size4u16 : shapeSafe 16 7 (phase 16 16 4) ∧ singleSafe 16 (uniform 16 16 4) := by
  rw [←s4.C,←s4.V]
  decide +kernel
theorem size5u16 : shapeSafe 16 6 (phase 16 16 5) ∧ singleSafe 16 (uniform 16 16 5) := by
  rw [←s5.C,←s5.V]
  decide +kernel
theorem size6u16 : shapeSafe 16 5 (phase 16 16 6) ∧ singleSafe 16 (uniform 16 16 6) := by
  rw [←s6.C,←s6.V]
  decide +kernel
theorem size7u16 : shapeSafe 16 4 (phase 16 16 7) ∧ singleSafe 16 (uniform 16 16 7) := by
  rw [←s7.C,←s7.V]
  decide +kernel
theorem size8u16 : shapeSafe 16 3 (phase 16 16 8) ∧ singleSafe 16 (uniform 16 16 8) := by
  rw [←s8.C,←s8.V]
  decide +kernel
theorem size9u16 : shapeSafe 16 2 (phase 16 16 9) ∧ singleSafe 16 (uniform 16 16 9) := by
  rw [←C9,←V9]
  decide +kernel
theorem size10u16 : shapeSafe 16 1 (phase 16 16 10) ∧ singleSafe 16 (uniform 16 16 10) := by
  rw [←C10,←V10]
  decide +kernel
theorem size10u32 : shapeSafe 16 1 (phase 32 16 10) ∧ singleSafe 16 (uniform 32 16 10) := by
  rw [←W32.FH,←W32.GH]
  decide +kernel
theorem size10u64 : shapeSafe 16 1 (phase 64 16 10) ∧ singleSafe 16 (uniform 64 16 10) := by
  rw [←W64.FH,←W64.GH]
  decide +kernel
theorem sizeAll : (shapeSafe 16 10 (phase 16 16 1) ∧ singleSafe 16 (uniform 16 16 1)) ∧ (shapeSafe 16 9 (phase 16 16 2) ∧ singleSafe 16 (uniform 16 16 2)) ∧ (shapeSafe 16 8 (phase 16 16 3) ∧ singleSafe 16 (uniform 16 16 3)) ∧ (shapeSafe 16 7 (phase 16 16 4) ∧ singleSafe 16 (uniform 16 16 4)) ∧ (shapeSafe 16 6 (phase 16 16 5) ∧ singleSafe 16 (uniform 16 16 5)) ∧ (shapeSafe 16 5 (phase 16 16 6) ∧ singleSafe 16 (uniform 16 16 6)) ∧ (shapeSafe 16 4 (phase 16 16 7) ∧ singleSafe 16 (uniform 16 16 7)) ∧ (shapeSafe 16 3 (phase 16 16 8) ∧ singleSafe 16 (uniform 16 16 8)) ∧ (shapeSafe 16 2 (phase 16 16 9) ∧ singleSafe 16 (uniform 16 16 9)) ∧ (shapeSafe 16 1 (phase 16 16 10) ∧ singleSafe 16 (uniform 16 16 10)) ∧ (shapeSafe 16 1 (phase 32 16 10) ∧ singleSafe 16 (uniform 32 16 10)) ∧ (shapeSafe 16 1 (phase 64 16 10) ∧ singleSafe 16 (uniform 64 16 10)) :=
  ⟨size1u16,size2u16,size3u16,size4u16,size5u16,size6u16,size7u16,size8u16,size9u16,size10u16,size10u32,size10u64⟩
#print axioms size1u16
#print axioms size2u16
#print axioms size3u16
#print axioms size4u16
#print axioms size5u16
#print axioms size6u16
#print axioms size7u16
#print axioms size8u16
#print axioms size9u16
#print axioms size10u16
#print axioms size10u32
#print axioms size10u64
#print axioms sizeAll
end Alias29.Integer.Alias29Check16
