import Alias29SizeTest
namespace Alias29.Integer
set_option maxRecDepth 60000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
def short (u q : Nat) := ∀ d ≤ 10, singleSafe q (uniform u q d)
instance (u q : Nat) : Decidable (short u q) := by unfold short;infer_instance
theorem shortAll : ∀ q ≤ 6, short 16 q ∧ short 32 q ∧ short 64 q := by decide +kernel
#print axioms shortAll
end Alias29.Integer
