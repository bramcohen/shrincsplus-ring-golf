import Uniform2754Load19Join
noncomputable section
namespace Alias29.Integer.Recover.Load19
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
local instance (q j : Nat) (F : Nat → Nat) :
    Decidable (Short2755.Primary.RootGame.Alias29.Reentry.Early.safe q j F) := by
  unfold Short2755.Primary.RootGame.Alias29.Reentry.Early.safe
  dsimp only
  infer_instance
theorem size1u16 : Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 10 (phase 16 19 1) ∧ singleSafe 19 (uniform 16 19 1) := by
  rw [←C1,←V1]
  decide +kernel
theorem size2u16 : Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 9 (phase 16 19 2) ∧ singleSafe 19 (uniform 16 19 2) := by
  rw [←C2,←V2]
  decide +kernel
theorem size3u16 : Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 8 (phase 16 19 3) ∧ singleSafe 19 (uniform 16 19 3) := by
  rw [←C3,←V3]
  decide +kernel
theorem size4u16 : Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 7 (phase 16 19 4) ∧ singleSafe 19 (uniform 16 19 4) := by
  rw [←C4,←V4]
  decide +kernel
theorem size5u16 : Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 6 (phase 16 19 5) ∧ singleSafe 19 (uniform 16 19 5) := by
  rw [←C5,←V5]
  decide +kernel
theorem size6u16 : Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 5 (phase 16 19 6) ∧ singleSafe 19 (uniform 16 19 6) := by
  rw [←C6,←V6]
  decide +kernel
theorem size7u16 : Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 4 (phase 16 19 7) ∧ singleSafe 19 (uniform 16 19 7) := by
  rw [←C7,←V7]
  decide +kernel
theorem size8u16 : Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 3 (phase 16 19 8) ∧ singleSafe 19 (uniform 16 19 8) := by
  rw [←C8,←V8]
  decide +kernel
theorem size9u16 : Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 2 (phase 16 19 9) ∧ singleSafe 19 (uniform 16 19 9) := by
  rw [←C9,←V9]
  decide +kernel
theorem size10u16 : Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 1 (phase 16 19 10) ∧ singleSafe 19 (uniform 16 19 10) := by
  rw [←C10,←V10]
  decide +kernel
theorem size10u32 : Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 1 (phase 32 19 10) ∧ singleSafe 19 (uniform 32 19 10) := by
  rw [←W32.FH,←W32.GH]
  decide +kernel
theorem size10u64 : Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 1 (phase 64 19 10) ∧ singleSafe 19 (uniform 64 19 10) := by
  rw [←W64.FH,←W64.GH]
  decide +kernel
theorem sizeAll : (Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 10 (phase 16 19 1) ∧ singleSafe 19 (uniform 16 19 1)) ∧ (Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 9 (phase 16 19 2) ∧ singleSafe 19 (uniform 16 19 2)) ∧ (Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 8 (phase 16 19 3) ∧ singleSafe 19 (uniform 16 19 3)) ∧ (Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 7 (phase 16 19 4) ∧ singleSafe 19 (uniform 16 19 4)) ∧ (Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 6 (phase 16 19 5) ∧ singleSafe 19 (uniform 16 19 5)) ∧ (Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 5 (phase 16 19 6) ∧ singleSafe 19 (uniform 16 19 6)) ∧ (Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 4 (phase 16 19 7) ∧ singleSafe 19 (uniform 16 19 7)) ∧ (Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 3 (phase 16 19 8) ∧ singleSafe 19 (uniform 16 19 8)) ∧ (Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 2 (phase 16 19 9) ∧ singleSafe 19 (uniform 16 19 9)) ∧ (Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 1 (phase 16 19 10) ∧ singleSafe 19 (uniform 16 19 10)) ∧ (Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 1 (phase 32 19 10) ∧ singleSafe 19 (uniform 32 19 10)) ∧ (Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 19 1 (phase 64 19 10) ∧ singleSafe 19 (uniform 64 19 10)) :=
  ⟨size1u16,size2u16,size3u16,size4u16,size5u16,size6u16,size7u16,size8u16,size9u16,size10u16,size10u32,size10u64⟩
#print axioms sizeAll

end Alias29.Integer.Recover.Load19
