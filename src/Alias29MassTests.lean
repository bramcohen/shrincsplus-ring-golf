import Alias29GridOrder
namespace Alias29.Integer
set_option maxRecDepth 65000
set_option maxHeartbeats 75000000
set_option exponentiation.threshold 1400000
def fineTest (b s k a c : Nat) :=
    divisor b k a c ≤ 2^135 ∧ ∀ i ≤ k+a+c,
      scalar b s k a c i ≤ 2^21 * divisor b k a c
instance (b s k a c : Nat) : Decidable (fineTest b s k a c) := by unfold fineTest;infer_instance
def massTest (b s : Nat) :=
  ∀ k < 11, ∀ a < 7, ∀ c < 7-a, k+a+c≤10 → blocked s a c=false → fineTest b s k a c
instance (b s : Nat) : Decidable (massTest b s) := by unfold massTest;infer_instance
theorem checkedMass : ∀ b < 9, ∀ s < 5, legalSlot b s → massTest b s := by decide +kernel
theorem checkedCoef : ∀ n ≤ 28, ∀ a < 7, ∀ c < 7-a,
    coef (pair 1^n) a c ≤ 2048^(a+c) := by decide +kernel
#print axioms checkedMass
#print axioms checkedCoef
end Alias29.Integer
