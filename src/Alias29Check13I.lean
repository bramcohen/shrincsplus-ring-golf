import Alias29SizeTest
import Alias29Check13G
namespace Alias29.Integer.Alias29Check13
set_option maxRecDepth 75000
set_option maxHeartbeats 95000000
set_option exponentiation.threshold 1400000
theorem size1u16 : shapeSafe 13 10 (phase 16 13 1) ∧ singleSafe 13 (uniform 16 13 1) := by
  rw [←s1.C,←s1.V]
  decide +kernel
theorem size2u16 : shapeSafe 13 9 (phase 16 13 2) ∧ singleSafe 13 (uniform 16 13 2) := by
  rw [←s2.C,←s2.V]
  decide +kernel
theorem size3u16 : shapeSafe 13 8 (phase 16 13 3) ∧ singleSafe 13 (uniform 16 13 3) := by
  rw [←s3.C,←s3.V]
  decide +kernel
theorem size4u16 : shapeSafe 13 7 (phase 16 13 4) ∧ singleSafe 13 (uniform 16 13 4) := by
  rw [←s4.C,←s4.V]
  decide +kernel
theorem size5u16 : shapeSafe 13 6 (phase 16 13 5) ∧ singleSafe 13 (uniform 16 13 5) := by
  rw [←s5.C,←s5.V]
  decide +kernel
theorem size6u16 : shapeSafe 13 5 (phase 16 13 6) ∧ singleSafe 13 (uniform 16 13 6) := by
  rw [←s6.C,←s6.V]
  decide +kernel
theorem size7u16 : shapeSafe 13 4 (phase 16 13 7) ∧ singleSafe 13 (uniform 16 13 7) := by
  rw [←s7.C,←s7.V]
  decide +kernel
theorem size8u16 : shapeSafe 13 3 (phase 16 13 8) ∧ singleSafe 13 (uniform 16 13 8) := by
  rw [←s8.C,←s8.V]
  decide +kernel
theorem size9u16 : shapeSafe 13 2 (phase 16 13 9) ∧ singleSafe 13 (uniform 16 13 9) := by
  rw [←C9,←V9]
  decide +kernel
theorem size10u16 : shapeSafe 13 1 (phase 16 13 10) ∧ singleSafe 13 (uniform 16 13 10) := by
  rw [←C10,←V10]
  decide +kernel
theorem size10u32 : shapeSafe 13 1 (phase 32 13 10) ∧ singleSafe 13 (uniform 32 13 10) := by
  rw [←W32.FH,←W32.GH]
  decide +kernel
theorem size10u64 : shapeSafe 13 1 (phase 64 13 10) ∧ singleSafe 13 (uniform 64 13 10) := by
  rw [←W64.FH,←W64.GH]
  decide +kernel
theorem sizeAll : (shapeSafe 13 10 (phase 16 13 1) ∧ singleSafe 13 (uniform 16 13 1)) ∧ (shapeSafe 13 9 (phase 16 13 2) ∧ singleSafe 13 (uniform 16 13 2)) ∧ (shapeSafe 13 8 (phase 16 13 3) ∧ singleSafe 13 (uniform 16 13 3)) ∧ (shapeSafe 13 7 (phase 16 13 4) ∧ singleSafe 13 (uniform 16 13 4)) ∧ (shapeSafe 13 6 (phase 16 13 5) ∧ singleSafe 13 (uniform 16 13 5)) ∧ (shapeSafe 13 5 (phase 16 13 6) ∧ singleSafe 13 (uniform 16 13 6)) ∧ (shapeSafe 13 4 (phase 16 13 7) ∧ singleSafe 13 (uniform 16 13 7)) ∧ (shapeSafe 13 3 (phase 16 13 8) ∧ singleSafe 13 (uniform 16 13 8)) ∧ (shapeSafe 13 2 (phase 16 13 9) ∧ singleSafe 13 (uniform 16 13 9)) ∧ (shapeSafe 13 1 (phase 16 13 10) ∧ singleSafe 13 (uniform 16 13 10)) ∧ (shapeSafe 13 1 (phase 32 13 10) ∧ singleSafe 13 (uniform 32 13 10)) ∧ (shapeSafe 13 1 (phase 64 13 10) ∧ singleSafe 13 (uniform 64 13 10)) :=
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
end Alias29.Integer.Alias29Check13
