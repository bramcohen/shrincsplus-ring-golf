import Alias29SizeTest
import Alias29Check18G
namespace Alias29.Integer.Alias29Check18
set_option maxRecDepth 75000
set_option maxHeartbeats 95000000
set_option exponentiation.threshold 1400000
theorem size1u16 : shapeSafe 18 10 (phase 16 18 1) ∧ singleSafe 18 (uniform 16 18 1) := by
  rw [←s1.C,←s1.V]
  decide +kernel
theorem size2u16 : shapeSafe 18 9 (phase 16 18 2) ∧ singleSafe 18 (uniform 16 18 2) := by
  rw [←s2.C,←s2.V]
  decide +kernel
theorem size3u16 : shapeSafe 18 8 (phase 16 18 3) ∧ singleSafe 18 (uniform 16 18 3) := by
  rw [←s3.C,←s3.V]
  decide +kernel
theorem size4u16 : shapeSafe 18 7 (phase 16 18 4) ∧ singleSafe 18 (uniform 16 18 4) := by
  rw [←s4.C,←s4.V]
  decide +kernel
theorem size5u16 : shapeSafe 18 6 (phase 16 18 5) ∧ singleSafe 18 (uniform 16 18 5) := by
  rw [←s5.C,←s5.V]
  decide +kernel
theorem size6u16 : shapeSafe 18 5 (phase 16 18 6) ∧ singleSafe 18 (uniform 16 18 6) := by
  rw [←s6.C,←s6.V]
  decide +kernel
theorem size7u16 : shapeSafe 18 4 (phase 16 18 7) ∧ singleSafe 18 (uniform 16 18 7) := by
  rw [←s7.C,←s7.V]
  decide +kernel
theorem size8u16 : shapeSafe 18 3 (phase 16 18 8) ∧ singleSafe 18 (uniform 16 18 8) := by
  rw [←s8.C,←s8.V]
  decide +kernel
theorem size9u16 : shapeSafe 18 2 (phase 16 18 9) ∧ singleSafe 18 (uniform 16 18 9) := by
  rw [←C9,←V9]
  decide +kernel
theorem size10u16 : shapeSafe 18 1 (phase 16 18 10) ∧ singleSafe 18 (uniform 16 18 10) := by
  rw [←C10,←V10]
  decide +kernel
theorem size10u32 : shapeSafe 18 1 (phase 32 18 10) ∧ singleSafe 18 (uniform 32 18 10) := by
  rw [←W32.FH,←W32.GH]
  decide +kernel
theorem size10u64 : shapeSafe 18 1 (phase 64 18 10) ∧ singleSafe 18 (uniform 64 18 10) := by
  rw [←W64.FH,←W64.GH]
  decide +kernel
theorem sizeAll : (shapeSafe 18 10 (phase 16 18 1) ∧ singleSafe 18 (uniform 16 18 1)) ∧ (shapeSafe 18 9 (phase 16 18 2) ∧ singleSafe 18 (uniform 16 18 2)) ∧ (shapeSafe 18 8 (phase 16 18 3) ∧ singleSafe 18 (uniform 16 18 3)) ∧ (shapeSafe 18 7 (phase 16 18 4) ∧ singleSafe 18 (uniform 16 18 4)) ∧ (shapeSafe 18 6 (phase 16 18 5) ∧ singleSafe 18 (uniform 16 18 5)) ∧ (shapeSafe 18 5 (phase 16 18 6) ∧ singleSafe 18 (uniform 16 18 6)) ∧ (shapeSafe 18 4 (phase 16 18 7) ∧ singleSafe 18 (uniform 16 18 7)) ∧ (shapeSafe 18 3 (phase 16 18 8) ∧ singleSafe 18 (uniform 16 18 8)) ∧ (shapeSafe 18 2 (phase 16 18 9) ∧ singleSafe 18 (uniform 16 18 9)) ∧ (shapeSafe 18 1 (phase 16 18 10) ∧ singleSafe 18 (uniform 16 18 10)) ∧ (shapeSafe 18 1 (phase 32 18 10) ∧ singleSafe 18 (uniform 32 18 10)) ∧ (shapeSafe 18 1 (phase 64 18 10) ∧ singleSafe 18 (uniform 64 18 10)) :=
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
end Alias29.Integer.Alias29Check18
