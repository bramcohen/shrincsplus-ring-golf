import Uniform2754Load17Join
noncomputable section
namespace Alias29.Integer.Recover.Load17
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
private abbrev SZ (u j k : Nat) := Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 17 j (phase u 17 k) ∧ singleSafe 17 (uniform u 17 k)
private theorem szOf {u j k : Nat} {c v : Nat → Nat} (hc : c = phase u 17 k) (hv : v = uniform u 17 k)
    (h : Short2755.Primary.RootGame.Alias29.Reentry.Early.safe 17 j c ∧ singleSafe 17 v := by decide +kernel) : SZ u j k := by subst c v; exact h
theorem sizeAll : SZ 16 10 1 ∧ SZ 16 9 2 ∧ SZ 16 8 3 ∧ SZ 16 7 4 ∧ SZ 16 6 5 ∧ SZ 16 5 6 ∧ SZ 16 4 7 ∧ SZ 16 3 8 ∧ SZ 16 2 9 ∧ SZ 16 1 10 ∧ SZ 32 1 10 ∧ SZ 64 1 10 :=
  ⟨szOf C1 V1, szOf C2 V2, szOf C3 V3, szOf C4 V4, szOf C5 V5, szOf C6 V6, szOf C7 V7, szOf C8 V8, szOf C9 V9, szOf C10 V10, szOf W32.FH W32.GH, szOf W64.FH W64.GH⟩
#print axioms sizeAll

end Alias29.Integer.Recover.Load17
