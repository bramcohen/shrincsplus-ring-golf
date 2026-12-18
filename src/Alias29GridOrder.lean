import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 65000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1400000
def legalSlot (b s : Nat) := (b=0 ∧ s=4) ∨ (b=1 ∧ 1 ≤ s ∧ s≤3) ∨ ((b=2 ∨ b=8) ∧ s=0)
instance (b s : Nat) : Decidable (legalSlot b s) := by unfold legalSlot;infer_instance
def ordered (b s k a c : Nat) :=
  ∀ i ≤ k+a+c, ∀ j<12,
    let p := field (grid b s 0 k a c) (i*12+j)
    let r := field (grid b s 2 k a c) (i*12+j)
    p ≤ r ∧ (i=k+a+c → p=r)
instance (b s k a c : Nat) : Decidable (ordered b s k a c) := by unfold ordered;infer_instance
def orderCheck (b s : Nat) :=
  ∀ k < 7, k≠0 → ∀ a < 7-k, ∀ c < 7-k-a, blocked s a c = false → ordered b s k a c
instance (b s : Nat) : Decidable (orderCheck b s) := by unfold orderCheck;infer_instance
theorem gridOrder : ∀ b < 9, ∀ s < 5, legalSlot b s → orderCheck b s := by decide +kernel
#print axioms gridOrder
end Alias29.Integer
